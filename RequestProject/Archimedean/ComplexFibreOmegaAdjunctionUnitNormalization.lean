import RequestProject.Archimedean.ComplexFibreOmegaAdjunctionAssembly

/-! The assembled source tensor comparison preserves the actual pullback
adjunction unit on original arithmetic sections. The refinement map, original
common chart and both original factor sections remain explicit. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexFibreOmegaAdjunctionAssembly

private theorem iso_hom_inv_app {X : Scheme.{0}} {F G : X.Modules}
    (e : F ≅ G) (W : X.Opens) (x : Γ(G, W)) :
    e.hom.app W (e.inv.app W x) = x :=
  congrArg (fun q : G ⟶ G => q.app W x) e.inv_hom_id

/-- Transport the already normalized tensor-pullback comparison through
arbitrary source and factor isomorphisms before specializing its carriers. -/
private theorem conjugatedTensorPullback_unit_tmul
    {X Y : Scheme.{0}} (q : Y ⟶ X) {F G : X.Modules}
    {O N A : Y.Modules} {ι : Type} (U : ι → X.Opens)
    (cF : ∀ j, ArithCoh.Curves.ModuleTrivialOn F (U j))
    (cG : ∀ j, ArithCoh.Curves.ModuleTrivialOn G (U j))
    (hU : (⨆ j, U j) = ⊤)
    (EO : O ≅ (Scheme.Modules.pullback q).obj (sheafTensor F G))
    (EN : N ≅ (Scheme.Modules.pullback q).obj F)
    (EA : A ≅ (Scheme.Modules.pullback q).obj G)
    (j : ι) (W : X.Opens) (hW : W ≤ U j) (x : Γ(F, W)) (y : Γ(G, W)) :
    (EO ≪≫ originalTensorPullbackIso q U cF cG hU ≪≫
      sheafTensorIso EN.symm EA.symm).hom.app (q ⁻¹ᵁ W)
      (EO.inv.app (q ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
          (sheafTensor F G)).app W
          (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y)))) =
    sheafTensorSection N A (q ⁻¹ᵁ W)
      (EN.inv.app (q ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app F).app W x)
        ⊗ₜ[Γ(Y, q ⁻¹ᵁ W)]
       EA.inv.app (q ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app G).app W y)) := by
  change (sheafTensorMap EN.inv EA.inv).app (q ⁻¹ᵁ W)
    ((originalTensorPullbackIso q U cF cG hU).hom.app (q ⁻¹ᵁ W)
      (EO.hom.app (q ⁻¹ᵁ W) (EO.inv.app (q ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
          (sheafTensor F G)).app W
          (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y)))))) = _
  rw [iso_hom_inv_app,
    originalTensorPullbackIso_unit_tmul q U cF cG hU j W hW x y,
    sheafTensorSection_map]

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {S T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ S) (g : S ⟶ T)
variable [IsOpenImmersion (Spec.map (f ≫ g))]

/-- The actual tensor comparison respects every pair of original sections
on an original common frame chart. The proof-valued declaration infers the
full equality from the generic normalization, avoiding a duplicate elaboration
of the actual geometric carriers. No factor normalization is assumed. -/
def refinedOmegaTensorIso_unit_tmul
    (j : C.regularImmersion.ι × Fin (C.dimension + 1)) (W : C.X.Opens)
    (hW : W ≤ OriginalAdjunctionTensorCover.originalTensorCover C j)
    (x : Γ(arithmeticNormalDeterminant C, W))
    (y : Γ(arithmeticAmbientCanonical C, W)) :=
  conjugatedTensorPullback_unit_tmul
    (F := arithmeticNormalDeterminant C) (G := arithmeticAmbientCanonical C)
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ)
    (OriginalAdjunctionTensorCover.originalTensorCover C)
    (OriginalAdjunctionTensorCover.normalCoordinates C)
    (OriginalAdjunctionTensorCover.ambientCoordinates C)
    (OriginalAdjunctionTensorCover.cover C)
    (refinedLinePullbackIso C σ i f g (omegaAdj C))
    (refinedLinePullbackIso C σ i f g (arithmeticNormalDeterminant C))
    (refinedLinePullbackIso C σ i f g (arithmeticAmbientCanonical C))
    j W hW x y

end ArithCoh.Archimedean.ComplexFibreOmegaAdjunctionAssembly
