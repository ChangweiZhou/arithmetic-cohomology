import RequestProject.Archimedean.OriginalTensorPullbackNormalization
import RequestProject.Archimedean.ThetaFamily.OriginalIdealTensorKernelMap
import RequestProject.RelativeCanonical.PullbackUnit

/-!
# Pullback of the original binary ideal multiplication

The tensor comparison is the actual adjunction-normalized comparison on
an explicit common genuine frame cover. The scalar on the pulled-back
structure module is the original scheme map. No monoidal naturality,
surjectivity of a pullback unit, kernel preservation, or sequence comparison
is assumed.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Geom ArithCoh.Curves
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

private noncomputable local instance originalPullbackMulPresheafMonoidal
    {Z : Scheme.{0}} : MonoidalCategory (PresheafOfModules.{0} Z.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := Z.presheaf)

private theorem originalPullbackMulLeftUnit_tmul
    {Z : Scheme.{0}} (M : Z.Modules) (W : Z.Opens)
    (a : Γ(Z, W)) (b : Γ(M, W)) :
    (sheafTensorLeftUnitIso M).hom.app W
      (sheafTensorSection (SheafOfModules.unit Z.ringCatSheaf) M W
        (a ⊗ₜ[Γ(Z, W)] b)) = a • b := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.ringCatSheaf.val)
  have h :
      sheafTensorHomEquiv (SheafOfModules.unit Z.ringCatSheaf) M M
        (sheafTensorLeftUnitIso M).hom =
      (MonoidalCategory.leftUnitor M.val).hom := by
    change adj.homEquiv _ M
      ((PresheafOfModules.sheafification (𝟙 Z.ringCatSheaf.val)).map
        (MonoidalCategory.leftUnitor M.val).hom ≫ adj.counit.app M) = _
    exact (adj.homEquiv _ M).apply_symm_apply
      (MonoidalCategory.leftUnitor M.val).hom
  rw [sheafTensorSection_post, h]
  change (MonoidalCategory.leftUnitor (M.val.obj (op W))).hom
    (a ⊗ₜ[Γ(Z, W)] b) = a • b
  exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply a b

/-- The pullback-unit comparison applies the literal structural ring map. -/
private theorem originalPullbackMulUnit_scalar
    {X Y : Scheme.{0}} (f : Y ⟶ X) (W : X.Opens) (a : Γ(X, W)) :
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit X.ringCatSheaf)).app W a) = f.app W a := by
  have h :
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
        (SheafOfModules.unit X.ringCatSheaf)
        (SheafOfModules.unit Y.ringCatSheaf) (pullbackUnitIso f).hom =
      structureSheafMap f :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  have hw := congrArg
    (fun q : SheafOfModules.unit X.ringCatSheaf ⟶
      (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf) =>
        (Scheme.Modules.Hom.app q W) a) h
  rw [Adjunction.homEquiv_unit] at hw
  exact hw

/-- Test the pullback map through its adjunction mate and the original
common chart frames. This does not assert that the adjunction unit is onto. -/
private theorem originalPullbackMul_hom_ext
    {X Y : Scheme.{0}} (f : Y ⟶ X) {F G : X.Modules}
    {ι : Type} (U : ι → X.Opens)
    (A : ∀ i, ModuleTrivialOn F (U i))
    (B : ∀ i, ModuleTrivialOn G (U i)) (hU : (⨆ i, U i) = ⊤)
    {N : Y.Modules}
    {u v : (Scheme.Modules.pullback f).obj (sheafTensor F G) ⟶ N}
    (h : ∀ (i : ι) (a : Γ(F, U i)) (b : Γ(G, U i)),
      u.app (f ⁻¹ᵁ U i)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          (sheafTensor F G)).app (U i)
            (sheafTensorSection F G (U i) (a ⊗ₜ[Γ(X, U i)] b))) =
      v.app (f ⁻¹ᵁ U i)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          (sheafTensor F G)).app (U i)
            (sheafTensorSection F G (U i) (a ⊗ₜ[Γ(X, U i)] b)))) : u = v := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let g := productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B)
  let e : sheafTensor F G ≅ chartModule U g := tensorLineFrameIso U A B hU
  apply (adj.homEquiv (sheafTensor F G) N).injective
  apply (cancel_epi e.inv).1
  refine chartModule_hom_ext g hU ?_
  intro i
  let z : Γ(sheafTensor F G, U i) := e.inv.app (U i) (chartUnitFrame g i)
  let a : Γ(F, U i) := ((A i).e (U i) le_rfl).symm 1
  let b : Γ(G, U i) := ((B i).e (U i) le_rfl).symm
    (tensorLineCoordinate U A B hU i (U i) le_rfl z)
  have hz : sheafTensorSection F G (U i) (a ⊗ₜ[Γ(X, U i)] b) = z := by
    apply (tensorLineCoordinate U A B hU i (U i) le_rfl).injective
    rw [tensorLineCoordinate_tmul]
    simp only [a, b, LinearEquiv.apply_symm_apply, one_mul]
  simp only [Adjunction.homEquiv_unit]
  change u.app (f ⁻¹ᵁ U i)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (sheafTensor F G)).app (U i) z) =
    v.app (f ⁻¹ᵁ U i)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (sheafTensor F G)).app (U i) z)
  rw [← hz]
  exact h i a b

/-- The actual binary tensor-pullback comparison preserves the original
ideal multiplication into the original coefficient. Genuine common frames
are the only local inputs; the right side is the same original kernel map
followed by its literal insertion inclusion. -/
theorem originalIdealTensorPullback_multiplication
    {X Y D : Scheme.{0}} (f : Y ⟶ X) (s : D ⟶ X) [IsClosedImmersion s]
    (M : X.Modules) {ι : Type} (U : ι → X.Opens)
    (A : ∀ i, ModuleTrivialOn s.ker.toModules (U i))
    (B : ∀ i, ModuleTrivialOn M (U i)) (hU : (⨆ i, U i) = ⊤) :
    (originalTensorPullbackIso f U A B hU).hom ≫
      sheafTensorMap
        ((Scheme.Modules.pullback f).map s.ker.toModulesι ≫ (pullbackUnitIso f).hom)
        (𝟙 ((Scheme.Modules.pullback f).obj M)) ≫
      (sheafTensorLeftUnitIso ((Scheme.Modules.pullback f).obj M)).hom =
    (Scheme.Modules.pullback f).map
      (originalIdealTensorKernelMap s M ≫ (insertionSequence s M).f) := by
  rw [originalIdealTensorKernelMap_inclusion]
  apply originalPullbackMul_hom_ext f U A B hU
  intro i a b
  change (sheafTensorLeftUnitIso ((Scheme.Modules.pullback f).obj M)).hom.app
      (f ⁻¹ᵁ U i)
      ((sheafTensorMap
        ((Scheme.Modules.pullback f).map s.ker.toModulesι ≫ (pullbackUnitIso f).hom)
        (𝟙 ((Scheme.Modules.pullback f).obj M))).app (f ⁻¹ᵁ U i)
        ((originalTensorPullbackIso f U A B hU).hom.app (f ⁻¹ᵁ U i)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            (sheafTensor s.ker.toModules M)).app (U i)
              (sheafTensorSection s.ker.toModules M (U i)
                (a ⊗ₜ[Γ(X, U i)] b))))) = _
  rw [originalTensorPullbackIso_unit_tmul f U A B hU i (U i) le_rfl a b,
    sheafTensorSection_map, originalPullbackMulLeftUnit_tmul]
  change (show Γ(Y, f ⁻¹ᵁ U i) from
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U i)
      (((Scheme.Modules.pullback f).map s.ker.toModulesι).app (f ⁻¹ᵁ U i)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          s.ker.toModules).app (U i) a))) •
        (show Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U i) from
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app (U i) b) = _
  rw [pullbackUnit_naturality f s.ker.toModulesι (U i) a,
    originalPullbackMulUnit_scalar]
  rw [pullbackUnit_naturality f
    (sheafTensorMap s.ker.toModulesι (𝟙 M) ≫ (sheafTensorLeftUnitIso M).hom)
    (U i) (sheafTensorSection s.ker.toModules M (U i) (a ⊗ₜ[Γ(X, U i)] b))]
  change f.app (U i) (s.ker.toModulesι.app (U i) a) •
      (show Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U i) from
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app (U i) b) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app (U i)
      ((sheafTensorLeftUnitIso M).hom.app (U i)
        ((sheafTensorMap s.ker.toModulesι (𝟙 M)).app (U i)
          (sheafTensorSection s.ker.toModules M (U i) (a ⊗ₜ[Γ(X, U i)] b))))
  rw [sheafTensorSection_map, originalPullbackMulLeftUnit_tmul]
  exact (Scheme.Modules.Hom.app_smul
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
    (s.ker.toModulesι.app (U i) a) b).symm

end ArithCoh.Archimedean.ThetaFamily
