import RequestProject.Deligne.ArithmeticNegativeCartierPairingTensor
import RequestProject.SerreLambda.SheafTensorSectionExt
import RequestProject.DRR.Divisor.TwistTensor
import RequestProject.Mumford.SheafTensorSymmetry
import RequestProject.DRR.Divisor.AffineCommonFramesCore
import RequestProject.DRR.Divisor.PullbackChartCore

/-! Deligne §7.4: actual balanced negative twist and its original divisor
insertion. Common frames are produced from the original arithmetic surface,
Cartier divisor and lines. The whole kernel square fixes the coefficient and
makes the sheaf map independent of all frame/cover choices. Actual pure
section normalization and the chosen finite-projective-model lambda transport
are retained. Graded/model/base-change cube coherence, actual derived-RGamma
identification, independent Mumford12 and same-map metrics remain separate.

Private associator interiors narrowly adapt TensorCancellation.tensorAssocLineIso
and normalize its actual section action at default limits. Private ideal-action
interiors reuse the tracked OriginalKernelTensorMultiplicationCore bodies
against the accepted FULL TwistTensor owner (no Core facade overlay). -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Deligne
variable {X : Scheme.{0}} {ι : Type} {F G H : X.Modules}
  (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn F (U i))
  (B : ∀ i, ModuleTrivialOn G (U i)) (D : ∀ i, ModuleTrivialOn H (U i))
  (hU : (⨆ i, U i) = ⊤)
private def tripleLeftChart :
    sheafTensor (sheafTensor F G) H ≅ chartModule U
      (productChartCocycle (productChartCocycle (lineFrameCocycle U A)
        (lineFrameCocycle U B)) (lineFrameCocycle U D)) :=
  sheafTensorIso (tensorLineFrameIso U A B hU) (lineFrameIso U D hU).symm ≪≫
    chartTensorIso (fun _ _ => rfl) hU
private theorem tripleRight_transition (i j : ι) :
    (productChartCocycle (productChartCocycle (lineFrameCocycle U A)
      (lineFrameCocycle U B)) (lineFrameCocycle U D)).transition i j =
    (lineFrameCocycle U A).transition i j *
      (productChartCocycle (lineFrameCocycle U B) (lineFrameCocycle U D)).transition i j := by
  change ((_ * _) * _) = (_ * (_ * _))
  exact mul_assoc _ _ _
private def tripleRightChart :
    sheafTensor F (sheafTensor G H) ≅ chartModule U
      (productChartCocycle (productChartCocycle (lineFrameCocycle U A)
        (lineFrameCocycle U B)) (lineFrameCocycle U D)) :=
  sheafTensorIso (lineFrameIso U A hU).symm (tensorLineFrameIso U B D hU) ≪≫
    chartTensorIso (tripleRight_transition U A B D) hU
private def lineAssocOnFrames :
    sheafTensor (sheafTensor F G) H ≅ sheafTensor F (sheafTensor G H) :=
  tripleLeftChart U A B D hU ≪≫ (tripleRightChart U A B D hU).symm
private theorem tensorFrame_section (W : X.Opens) (x : Γ(F,W)) (y : Γ(G,W)) :
    (tensorLineFrameIso U A B hU).hom.app W
      (sheafTensorSection F G W (x ⊗ₜ[X.presheaf.obj (op W)] y)) =
    chartSecMul (fun _ _ => rfl)
      ((lineFrameIso U A hU).inv.app W x) ((lineFrameIso U B hU).inv.app W y) := by
  change (chartTensorIso (g := lineFrameCocycle U A) (g' := lineFrameCocycle U B)
    (g'' := productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B))
    (fun _ _ => rfl) hU).hom.app W
    ((sheafTensorMap (lineFrameIso U A hU).inv (lineFrameIso U B hU).inv).app W
      (sheafTensorSection F G W (x ⊗ₜ[X.presheaf.obj (op W)] y))) = _
  rw [sheafTensorSection_map, chartTensorIso_section]
private theorem tripleLeftChart_section (W : X.Opens)
    (x : Γ(F,W)) (y : Γ(G,W)) (z : Γ(H,W)) :
    (tripleLeftChart U A B D hU).hom.app W
      (sheafTensorSection (sheafTensor F G) H W
        (sheafTensorSection F G W (x ⊗ₜ[X.presheaf.obj (op W)] y) ⊗ₜ[X.presheaf.obj (op W)] z)) =
    chartSecMul (fun _ _ => rfl)
      (chartSecMul (fun _ _ => rfl)
        ((lineFrameIso U A hU).inv.app W x) ((lineFrameIso U B hU).inv.app W y))
      ((lineFrameIso U D hU).inv.app W z) := by
  change (chartTensorIso
    (g := productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B))
    (g' := lineFrameCocycle U D)
    (g'' := productChartCocycle (productChartCocycle (lineFrameCocycle U A)
      (lineFrameCocycle U B)) (lineFrameCocycle U D))
    (fun _ _ => rfl) hU).hom.app W
    ((sheafTensorMap (tensorLineFrameIso U A B hU).hom (lineFrameIso U D hU).inv).app W
      (sheafTensorSection (sheafTensor F G) H W
        (sheafTensorSection F G W (x ⊗ₜ[X.presheaf.obj (op W)] y) ⊗ₜ[X.presheaf.obj (op W)] z))) = _
  rw [sheafTensorSection_map, chartTensorIso_section, tensorFrame_section]
private theorem tripleRightChart_section (W : X.Opens)
    (x : Γ(F,W)) (y : Γ(G,W)) (z : Γ(H,W)) :
    (tripleRightChart U A B D hU).hom.app W
      (sheafTensorSection F (sheafTensor G H) W
        (x ⊗ₜ[X.presheaf.obj (op W)]
          sheafTensorSection G H W (y ⊗ₜ[X.presheaf.obj (op W)] z))) =
    chartSecMul (g := lineFrameCocycle U A)
      (g' := productChartCocycle (lineFrameCocycle U B) (lineFrameCocycle U D))
      (g'' := productChartCocycle
        (productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B))
        (lineFrameCocycle U D))
      (tripleRight_transition U A B D)
      ((lineFrameIso U A hU).inv.app W x)
      (chartSecMul (fun _ _ => rfl)
        ((lineFrameIso U B hU).inv.app W y) ((lineFrameIso U D hU).inv.app W z)) := by
  change (chartTensorIso
    (g := lineFrameCocycle U A)
    (g' := productChartCocycle (lineFrameCocycle U B) (lineFrameCocycle U D))
    (g'' := productChartCocycle
      (productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B))
      (lineFrameCocycle U D))
    (tripleRight_transition U A B D) hU).hom.app W
    ((sheafTensorMap (lineFrameIso U A hU).inv (tensorLineFrameIso U B D hU).hom).app W
      (sheafTensorSection F (sheafTensor G H) W
        (x ⊗ₜ[X.presheaf.obj (op W)]
          sheafTensorSection G H W (y ⊗ₜ[X.presheaf.obj (op W)] z)))) = _
  rw [sheafTensorSection_map, chartTensorIso_section, tensorFrame_section]

private theorem lineAssocOnFrames_section (W : X.Opens)
    (x : Γ(F,W)) (y : Γ(G,W)) (z : Γ(H,W)) :
    (lineAssocOnFrames U A B D hU).hom.app W
      (sheafTensorSection (sheafTensor F G) H W
        (sheafTensorSection F G W (x ⊗ₜ[X.presheaf.obj (op W)] y)
          ⊗ₜ[X.presheaf.obj (op W)] z)) =
    sheafTensorSection F (sheafTensor G H) W
      (x ⊗ₜ[X.presheaf.obj (op W)]
        sheafTensorSection G H W (y ⊗ₜ[X.presheaf.obj (op W)] z)) := by
  apply ((((SheafOfModules.evaluation X.ringCatSheaf (op W)).mapIso
    (tripleRightChart U A B D hU))).toLinearEquiv).injective
  change ((((SheafOfModules.evaluation X.ringCatSheaf (op W)).mapIso
    (tripleRightChart U A B D hU))).toLinearEquiv)
    (((((SheafOfModules.evaluation X.ringCatSheaf (op W)).mapIso
    (tripleRightChart U A B D hU))).toLinearEquiv).symm
      ((tripleLeftChart U A B D hU).hom.app W
        (sheafTensorSection (sheafTensor F G) H W
          (sheafTensorSection F G W (x ⊗ₜ[X.presheaf.obj (op W)] y)
            ⊗ₜ[X.presheaf.obj (op W)] z)))) =
    (tripleRightChart U A B D hU).hom.app W
      (sheafTensorSection F (sheafTensor G H) W
        (x ⊗ₜ[X.presheaf.obj (op W)]
          sheafTensorSection G H W (y ⊗ₜ[X.presheaf.obj (op W)] z)))
  rw [LinearEquiv.apply_symm_apply, tripleLeftChart_section, tripleRightChart_section]
  apply ChartSec.ext'
  intro i
  exact mul_assoc _ _ _

end ArithCoh.Deligne
namespace ArithCoh.DRR.Divisor
variable {X D : Scheme.{0}} (ι : D ⟶ X) (N : X.Modules)

/-- The ACTUAL sheafification of the original Cartier ideal
multiplication from the repo, with unchanged coefficient sheaf N.
It is the unique sheaf map whose pure-section action is
`idealMulPresheaf`, not an arbitrary line equivalence. -/
private def originalIdealActionSheaf :
    sheafTensor (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N ⟶ N :=
  sheafTensorLift
    (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N N
    (idealMulPresheaf ι N)

/-- The genuine kernel/tensor sheaf isomorphism is normalized by
the SAME original presheaf multiplication that constructed it.
This identifies the actual adjunction mate, not a selected frame. -/
private theorem twistDownTensorIso_homEquiv (hN : LocallyRankOne N) :
    sheafTensorHomEquiv
      (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N (twistDown ι N)
      (twistDownTensorIso ι N hN).hom =
        idealMulKernel ι N := by
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)
  change adj.homEquiv _ _
      ((PresheafOfModules.sheafification
        (𝟙 X.ringCatSheaf.val)).map (idealMulKernel ι N) ≫
          adj.counit.app (twistDown ι N)) = _
  exact (adj.homEquiv _ (twistDown ι N)).apply_symm_apply
    (idealMulKernel ι N)

/-- Actual pure-tensor formula for the ORIGINAL sheafified ideal
action. It uses the constructed `sheafTensorLift` and the
already proved `idealMulPresheaf_tmul`. -/
private theorem originalIdealActionSheaf_tmul
    (W : X.Opens)
    (a : Γ(twistDown ι (SheafOfModules.unit X.ringCatSheaf), W))
    (s : Γ(N, W)) :
    (originalIdealActionSheaf ι N).app W
      (sheafTensorSection
        (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W
          (a ⊗ₜ[Γ(X, W)] s)) =
    (show Γ(X, W) from (CategoryTheory.Limits.kernel.ι
      ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
        (SheafOfModules.unit X.ringCatSheaf))).app W a) • s := by
  rw [sheafTensorSection_post, originalIdealActionSheaf, sheafTensorLift_spec]
  change ((idealMulPresheaf ι N).app (op W))
    (a ⊗ₜ[Γ(X, W)] s) = _
  exact idealMulPresheaf_tmul ι N W a s

/-- THE genuine original single-Cartier kernel-inclusion map is the
sheafified ideal action. This is an equality of original O_X-module
morphisms, not a Picard class. It is proven on the sheafification
unit, with arbitrary global tensor-sheaf sections handled by
`sheafTensorSection_hom_ext` rather than falsely assuming
global pure-tensor surjectivity. -/
private theorem twistDownTensorIso_comp_originalKernelInclusion
    (hN : LocallyRankOne N) :
    (twistDownTensorIso ι N hN).hom ≫
        (insertionSequence ι N).f =
      originalIdealActionSheaf ι N := by
  apply sheafTensorSection_hom_ext
  intro W a s
  let z := a ⊗ₜ[Γ(X, W)] s
  have hIso := sheafTensorSection_post
    (twistDownTensorIso ι N hN).hom W z
  rw [twistDownTensorIso_homEquiv ι N hN] at hIso
  have hKernel := congrArg
    (fun f => (f.app (op W)) z)
    (idealMulKernel_comp_ι ι N)
  change
    ((insertionSequence ι N).f).app W
      ((idealMulKernel ι N).app (op W) z) =
        (idealMulPresheaf ι N).app (op W) z at hKernel
  have hLift := sheafTensorSection_post
    (originalIdealActionSheaf ι N) W z
  rw [originalIdealActionSheaf, sheafTensorLift_spec] at hLift
  calc
    ((twistDownTensorIso ι N hN).hom ≫
        (insertionSequence ι N).f).app W
        (sheafTensorSection
          (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W z) =
      ((insertionSequence ι N).f).app W
        ((twistDownTensorIso ι N hN).hom.app W
          (sheafTensorSection
            (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W z)) := rfl
    _ = ((insertionSequence ι N).f).app W
      ((idealMulKernel ι N).app (op W) z) :=
        congrArg (fun t => ((insertionSequence ι N).f).app W t) hIso
    _ = (idealMulPresheaf ι N).app (op W) z := hKernel
    _ = (originalIdealActionSheaf ι N).app W
        (sheafTensorSection
          (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W z) := hLift.symm


end ArithCoh.DRR.Divisor

namespace ArithCoh.Deligne
attribute [local irreducible] ArithCoh.DRR.Divisor.twistDownTensorIso
open ArithCoh.DRR.Divisor ArithCoh.Mumford.SheafTensorSymmetry
variable {X Y : Scheme.{0}} (j : Y ⟶ X) (L N : X.Modules)
  (hL : LocallyRankOne L) (hN : LocallyRankOne N)
  {ι : Type} (U : ι → X.Opens)
  (A : ∀ i, ModuleTrivialOn L (U i))
  (B : ∀ i, ModuleTrivialOn (twistDown j (SheafOfModules.unit X.ringCatSheaf)) (U i))
  (D : ∀ i, ModuleTrivialOn N (U i)) (hU : (⨆ i, U i) = ⊤)
private def balancedTwistOnFrames :
    sheafTensor L (twistDown j N) ≅ twistDown j (sheafTensor L N) :=
  sheafTensorIso (Iso.refl L) (twistDownTensorIso j N hN).symm ≪≫
    (lineAssocOnFrames U A B D hU).symm ≪≫
    sheafTensorIso (sheafTensorCommIso L _) (Iso.refl N) ≪≫
    lineAssocOnFrames U B A D hU ≪≫
    twistDownTensorIso j (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN)

private theorem lineAssocOnFrames_inv_section
    {ι : Type} {F G H : X.Modules} (V : ι → X.Opens)
    (a : ∀ i, ModuleTrivialOn F (V i)) (b : ∀ i, ModuleTrivialOn G (V i))
    (d : ∀ i, ModuleTrivialOn H (V i)) (hV : (⨆ i, V i) = ⊤)
    (W : X.Opens) (x : Γ(F,W)) (y : Γ(G,W)) (z : Γ(H,W)) :
    (lineAssocOnFrames V a b d hV).inv.app W
      (sheafTensorSection F (sheafTensor G H) W
        (x ⊗ₜ[X.presheaf.obj (op W)]
          sheafTensorSection G H W (y ⊗ₜ[X.presheaf.obj (op W)] z))) =
    sheafTensorSection (sheafTensor F G) H W
      (sheafTensorSection F G W (x ⊗ₜ[X.presheaf.obj (op W)] y)
        ⊗ₜ[X.presheaf.obj (op W)] z) := by
  let e := (((SheafOfModules.evaluation X.ringCatSheaf (op W)).mapIso
    (lineAssocOnFrames V a b d hV))).toLinearEquiv
  change e.symm _ = _
  apply e.symm_apply_eq.mpr
  exact (lineAssocOnFrames_section V a b d hV W x y z).symm

private theorem iso_inv_hom_app {P Q : X.Modules} (e : P ≅ Q)
    (W : X.Opens) (x : Γ(P,W)) : e.inv.app W (e.hom.app W x) = x :=
  congrArg (fun f : P ⟶ P => f.app W x) e.hom_inv_id

private theorem balancedTwistOnFrames_section (W : X.Opens) (l : Γ(L,W))
    (a : Γ(twistDown j (SheafOfModules.unit X.ringCatSheaf),W)) (n : Γ(N,W)) :
    (balancedTwistOnFrames j L N hL hN U A B D hU).hom.app W
      (sheafTensorSection L (twistDown j N) W
        (l ⊗ₜ[X.presheaf.obj (op W)]
          (twistDownTensorIso j N hN).hom.app W
            (sheafTensorSection _ N W (a ⊗ₜ[X.presheaf.obj (op W)] n)))) =
    (twistDownTensorIso j (sheafTensor L N)
      (sheafTensor_locallyRankOne L N hL hN)).hom.app W
      (sheafTensorSection _ (sheafTensor L N) W
        (a ⊗ₜ[X.presheaf.obj (op W)]
          sheafTensorSection L N W (l ⊗ₜ[X.presheaf.obj (op W)] n))) := by
  dsimp only [balancedTwistOnFrames, Iso.trans_hom, sheafTensorIso,
    Iso.symm_hom, Iso.refl_hom]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [sheafTensorSection_map]
  simp only [iso_inv_hom_app]
  change (twistDownTensorIso j (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN)).hom.app W
    ((lineAssocOnFrames U B A D hU).hom.app W
      ((sheafTensorMap (sheafTensorCommIso L _).hom (𝟙 N)).app W
        ((lineAssocOnFrames U A B D hU).inv.app W
          (sheafTensorSection L (sheafTensor _ N) W
            (l ⊗ₜ[X.presheaf.obj (op W)]
              sheafTensorSection _ N W (a ⊗ₜ[X.presheaf.obj (op W)] n)))))) = _
  rw [lineAssocOnFrames_inv_section, sheafTensorSection_map,
    sheafTensorCommIso_section]
  change (twistDownTensorIso j (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN)).hom.app W
    ((lineAssocOnFrames U B A D hU).hom.app W
      (sheafTensorSection (sheafTensor _ L) N W
        (sheafTensorSection _ L W (a ⊗ₜ[X.presheaf.obj (op W)] l)
          ⊗ₜ[X.presheaf.obj (op W)] n))) = _
  rw [lineAssocOnFrames_section]
end ArithCoh.Deligne
namespace ArithCoh.Deligne
open ArithCoh.Mumford.ExternalTensorSections ArithCoh.DRR.Divisor
variable {X : Scheme.{0}} {ι : Type} {F G H K : X.Modules}
  (U : ι → X.Opens) (B : ∀ i, ModuleTrivialOn G (U i))
  (D : ∀ i, ModuleTrivialOn H (U i)) (hU : (⨆ i, U i) = ⊤)
include B D hU in
private theorem tensorSection_pure_on_frame (i : ι) (W : X.Opens) (hW : W ≤ U i)
    (z : Γ(sheafTensor G H,W)) :
    ∃ x : Γ(G,W), ∃ y : Γ(H,W),
      sheafTensorSection G H W (x ⊗ₜ[X.presheaf.obj (op W)] y) = z := by
  refine ⟨((B i).e W hW).symm 1,
    ((D i).e W hW).symm (tensorLineCoordinate U B D hU i W hW z), ?_⟩
  apply (tensorLineCoordinate U B D hU i W hW).injective
  rw [tensorLineCoordinate_tmul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, one_mul]

include U B D hU in
private theorem tensorTriple_hom_ext
    (f g : sheafTensor F (sheafTensor G H) ⟶ K)
    (hh : ∀ (W : X.Opens) (x : Γ(F,W)) (y : Γ(G,W)) (z : Γ(H,W)),
      f.app W (sheafTensorSection F (sheafTensor G H) W
        (x ⊗ₜ[X.presheaf.obj (op W)]
          sheafTensorSection G H W (y ⊗ₜ[X.presheaf.obj (op W)] z))) =
      g.app W (sheafTensorSection F (sheafTensor G H) W
        (x ⊗ₜ[X.presheaf.obj (op W)]
          sheafTensorSection G H W (y ⊗ₜ[X.presheaf.obj (op W)] z)))) : f = g := by
  apply sheafTensorSection_hom_ext
  intro W x v
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨K.presheaf,K.isSheaf⟩
    (fun i => W ⊓ U i) W (fun i => homOfLE inf_le_left)
    (chartMap_cover U hU W) _ _ (fun i => ?_)
  change moduleRes K inf_le_left (f.app W _) =
    moduleRes K inf_le_left (g.app W _)
  rw [← app_moduleRes, ← app_moduleRes]
  rw [sheafTensorSection_res]
  obtain ⟨y,z,hyz⟩ := tensorSection_pure_on_frame U B D hU i (W ⊓ U i)
    inf_le_right (moduleRes (sheafTensor G H) inf_le_left v)
  rw [← hyz]
  exact hh _ _ _ _
end ArithCoh.Deligne
namespace ArithCoh.DRR.Divisor
variable {X Y : Scheme.{0}} (j : Y ⟶ X) (N : X.Modules)
private theorem twistDownTensorIso_kernel_section (hN : LocallyRankOne N)
    (W : X.Opens) (a : Γ(twistDown j (SheafOfModules.unit X.ringCatSheaf),W))
    (n : Γ(N,W)) :
    ((insertionSequence j N).f).app W
      ((twistDownTensorIso j N hN).hom.app W
        (sheafTensorSection _ N W (a ⊗ₜ[X.presheaf.obj (op W)] n))) =
    (show X.presheaf.obj (op W) from (CategoryTheory.Limits.kernel.ι
      ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
        (SheafOfModules.unit X.ringCatSheaf))).app W a) • n := by
  have h := congrArg (fun f => f.app W
    (sheafTensorSection _ N W (a ⊗ₜ[X.presheaf.obj (op W)] n)))
    (twistDownTensorIso_comp_originalKernelInclusion j N hN)
  change ((insertionSequence j N).f).app W
    ((twistDownTensorIso j N hN).hom.app W _) = _ at h
  exact h.trans (originalIdealActionSheaf_tmul j N W a n)
end ArithCoh.DRR.Divisor

namespace ArithCoh.Deligne
open ArithCoh.DRR.Divisor ArithCoh.Mumford.SheafTensorSymmetry
variable {X Y : Scheme.{0}} (j : Y ⟶ X) (L N : X.Modules)
  (hL : LocallyRankOne L) (hN : LocallyRankOne N)
  {ι : Type} (U : ι → X.Opens)
  (A : ∀ i, ModuleTrivialOn L (U i))
  (B : ∀ i, ModuleTrivialOn (twistDown j (SheafOfModules.unit X.ringCatSheaf)) (U i))
  (D : ∀ i, ModuleTrivialOn N (U i)) (hU : (⨆ i, U i) = ⊤)
private theorem balancedTwistOnFrames_kernel_square :
    (balancedTwistOnFrames j L N hL hN U A B D hU).hom ≫
      (insertionSequence j (sheafTensor L N)).f =
    sheafTensorMap (𝟙 L) (insertionSequence j N).f := by
  let e := sheafTensorIso (Iso.refl L) (twistDownTensorIso j N hN)
  apply (cancel_epi e.hom).mp
  apply tensorTriple_hom_ext U B D hU
  intro W l a n
  change ((insertionSequence j (sheafTensor L N)).f).app W
    ((balancedTwistOnFrames j L N hL hN U A B D hU).hom.app W
      ((sheafTensorMap (𝟙 L) (twistDownTensorIso j N hN).hom).app W
        (sheafTensorSection L (sheafTensor _ N) W
          (l ⊗ₜ[X.presheaf.obj (op W)]
            sheafTensorSection _ N W (a ⊗ₜ[X.presheaf.obj (op W)] n))))) =
    (sheafTensorMap (𝟙 L) (insertionSequence j N).f).app W
      ((sheafTensorMap (𝟙 L) (twistDownTensorIso j N hN).hom).app W
        (sheafTensorSection L (sheafTensor _ N) W
          (l ⊗ₜ[X.presheaf.obj (op W)]
            sheafTensorSection _ N W (a ⊗ₜ[X.presheaf.obj (op W)] n))))
  rw [sheafTensorSection_map]
  change ((insertionSequence j (sheafTensor L N)).f).app W
    ((balancedTwistOnFrames j L N hL hN U A B D hU).hom.app W
      (sheafTensorSection L (twistDown j N) W
        (l ⊗ₜ[X.presheaf.obj (op W)] (twistDownTensorIso j N hN).hom.app W
          (sheafTensorSection _ N W (a ⊗ₜ[X.presheaf.obj (op W)] n))))) =
    (sheafTensorMap (𝟙 L) (insertionSequence j N).f).app W
      (sheafTensorSection L (twistDown j N) W
        (l ⊗ₜ[X.presheaf.obj (op W)] (twistDownTensorIso j N hN).hom.app W
          (sheafTensorSection _ N W (a ⊗ₜ[X.presheaf.obj (op W)] n))))
  rw [balancedTwistOnFrames_section]
  rw [twistDownTensorIso_kernel_section j (sheafTensor L N)
    (sheafTensor_locallyRankOne L N hL hN) W a
    (sheafTensorSection L N W (l ⊗ₜ[X.presheaf.obj (op W)] n))]
  have hm := sheafTensorSection_map (F := L) (F' := L)
    (G := twistDown j N) (G' := N) (𝟙 L) (insertionSequence j N).f W l
    ((twistDownTensorIso j N hN).hom.app W
      (sheafTensorSection _ N W (a ⊗ₜ[X.presheaf.obj (op W)] n)))
  have hk := twistDownTensorIso_kernel_section j N hN W a n
  have hz := congrArg (fun v : Γ(N,W) =>
    sheafTensorSection L N W (l ⊗ₜ[X.presheaf.obj (op W)] v)) hk
  have hm0 : (Scheme.Modules.Hom.app (𝟙 L) W) l = l := rfl
  rw [hm0] at hm
  calc
    _ = sheafTensorSection L N W (l ⊗ₜ[X.presheaf.obj (op W)]
      ((show X.presheaf.obj (op W) from (CategoryTheory.Limits.kernel.ι
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
          (SheafOfModules.unit X.ringCatSheaf))).app W a) • n)) := by
        rw [TensorProduct.tmul_smul, map_smul]
    _ = _ := hz.symm
    _ = _ := hm.symm
end ArithCoh.Deligne
namespace ArithCoh.Deligne
open ArithCoh.DRR.Divisor
variable {X Y : Scheme.{0}} (j : Y ⟶ X) (L N : X.Modules)
  (hL : LocallyRankOne L) (hN : LocallyRankOne N)
include hL hN in
private theorem exists_balancedNegativeTwist
    (hI : LocallyRankOne (twistDown j (SheafOfModules.unit X.ringCatSheaf))) :
    ∃ e : sheafTensor L (twistDown j N) ≅ twistDown j (sheafTensor L N),
      (e.hom ≫ (insertionSequence j (sheafTensor L N)).f =
        sheafTensorMap (𝟙 L) (insertionSequence j N).f) ∧
      (∀ (W : X.Opens) (l : Γ(L,W))
        (a : Γ(twistDown j (SheafOfModules.unit X.ringCatSheaf),W)) (n : Γ(N,W)),
        e.hom.app W (sheafTensorSection L (twistDown j N) W
          (l ⊗ₜ[X.presheaf.obj (op W)] (twistDownTensorIso j N hN).hom.app W
            (sheafTensorSection _ N W (a ⊗ₜ[X.presheaf.obj (op W)] n)))) =
        (twistDownTensorIso j (sheafTensor L N)
          (sheafTensor_locallyRankOne L N hL hN)).hom.app W
          (sheafTensorSection _ (sheafTensor L N) W
            (a ⊗ₜ[X.presheaf.obj (op W)]
              sheafTensorSection L N W (l ⊗ₜ[X.presheaf.obj (op W)] n)))) := by
  let c := commonFrames L (twistDown j (SheafOfModules.unit X.ringCatSheaf)) hL hI
  let hframes := ArithCoh.SerreLambda.localFrames_of_locallyRankOne N hN
  let U : X → X.Opens := fun x => c.U x ⊓ (hframes x).choose
  have hU : (⨆ x, U x) = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, c.mem x, (hframes x).choose_spec.1⟩
  let A : ∀ x, ModuleTrivialOn L (U x) := fun x => (c.A x).mono inf_le_left
  let B : ∀ x, ModuleTrivialOn (twistDown j (SheafOfModules.unit X.ringCatSheaf)) (U x) :=
    fun x => (c.B x).mono inf_le_left
  let D : ∀ x, ModuleTrivialOn N (U x) := fun x =>
    (hframes x).choose_spec.2.some.mono inf_le_right
  exact ⟨balancedTwistOnFrames j L N hL hN U A B D hU,
    balancedTwistOnFrames_kernel_square j L N hL hN U A B D hU,
    balancedTwistOnFrames_section j L N hL hN U A B D hU⟩

private theorem balancedNegativeTwist_unique
    (e f : sheafTensor L (twistDown j N) ≅ twistDown j (sheafTensor L N))
    (he : e.hom ≫ (insertionSequence j (sheafTensor L N)).f =
      sheafTensorMap (𝟙 L) (insertionSequence j N).f)
    (hf : f.hom ≫ (insertionSequence j (sheafTensor L N)).f =
      sheafTensorMap (𝟙 L) (insertionSequence j N).f) : e = f := by
  apply Iso.ext
  apply (cancel_mono (insertionSequence j (sheafTensor L N)).f).mp
  exact he.trans hf.symm
end ArithCoh.Deligne
namespace ArithCoh.Deligne
open ArithCoh.DRR.Divisor
open NumberField ArithCoh.SheafCoh
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (L N : C.X.Modules) (hL : LocallyRankOne L) (hN : LocallyRankOne N)

include hL hN in
private theorem arithmeticBalanced_exists :
    ∃ e : sheafTensor L (twistDown E.ι N) ≅ twistDown E.ι (sheafTensor L N),
      (e.hom ≫ (insertionSequence E.ι (sheafTensor L N)).f =
        sheafTensorMap (𝟙 L) (insertionSequence E.ι N).f) ∧
      (∀ (W : C.X.Opens) (l : Γ(L,W))
        (a : Γ(twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf),W)) (n : Γ(N,W)),
        e.hom.app W (sheafTensorSection L (twistDown E.ι N) W
          (l ⊗ₜ[C.X.presheaf.obj (op W)] (twistDownTensorIso E.ι N hN).hom.app W
            (sheafTensorSection _ N W (a ⊗ₜ[C.X.presheaf.obj (op W)] n)))) =
        (twistDownTensorIso E.ι (sheafTensor L N)
          (sheafTensor_locallyRankOne L N hL hN)).hom.app W
          (sheafTensorSection _ (sheafTensor L N) W
            (a ⊗ₜ[C.X.presheaf.obj (op W)]
              sheafTensorSection L N W (l ⊗ₜ[C.X.presheaf.obj (op W)] n)))) :=
  exists_balancedNegativeTwist E.ι L N hL hN
    (locallyRankOne_of_iso (twistDownUnitIso E.ι) E.cartier)

/-- The original balanced negative twist, normalized by the original Cartier
kernel inclusion. All common frames are produced from the actual line sheaves. -/
def arithmeticBalancedNegativeTwist :
    sheafTensor L (twistDown E.ι N) ≅ twistDown E.ι (sheafTensor L N) :=
  Classical.choose (arithmeticBalanced_exists C E L N hL hN)

/-- Whole original sheaf-map square, with coefficient one. -/
theorem arithmeticBalancedNegativeTwist_kernel_square :
    (arithmeticBalancedNegativeTwist C E L N hL hN).hom ≫
      (insertionSequence E.ι (sheafTensor L N)).f =
    sheafTensorMap (𝟙 L) (insertionSequence E.ι N).f :=
  (Classical.choose_spec (arithmeticBalanced_exists C E L N hL hN)).1

/-- On EVERY original pure section the balanced map retains the SAME
Cartier factor and the SAME original multiplication isomorphisms. -/
theorem arithmeticBalancedNegativeTwist_section
    (W : C.X.Opens) (l : Γ(L,W))
    (a : Γ(twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf),W)) (n : Γ(N,W)) :
    (arithmeticBalancedNegativeTwist C E L N hL hN).hom.app W
      (sheafTensorSection L (twistDown E.ι N) W
        (l ⊗ₜ[C.X.presheaf.obj (op W)] (twistDownTensorIso E.ι N hN).hom.app W
          (sheafTensorSection _ N W (a ⊗ₜ[C.X.presheaf.obj (op W)] n)))) =
    (twistDownTensorIso E.ι (sheafTensor L N)
      (sheafTensor_locallyRankOne L N hL hN)).hom.app W
      (sheafTensorSection _ (sheafTensor L N) W
        (a ⊗ₜ[C.X.presheaf.obj (op W)]
          sheafTensorSection L N W (l ⊗ₜ[C.X.presheaf.obj (op W)] n))) :=
  (Classical.choose_spec (arithmeticBalanced_exists C E L N hL hN)).2 W l a n

/-- Kernel normalization determines the actual map uniquely; in particular,
changing the chosen common frames or their cover cannot alter it. -/
theorem arithmeticBalancedNegativeTwist_unique
    (e : sheafTensor L (twistDown E.ι N) ≅ twistDown E.ι (sheafTensor L N))
    (he : e.hom ≫ (insertionSequence E.ι (sheafTensor L N)).f =
      sheafTensorMap (𝟙 L) (insertionSequence E.ι N).f) :
    e = arithmeticBalancedNegativeTwist C E L N hL hN :=
  balancedNegativeTwist_unique E.ι L N e _ he
    (arithmeticBalancedNegativeTwist_kernel_square C E L N hL hN)

attribute [local irreducible] integralDeterminantData commonCechFiniteModel
  arithmeticLambdaIsoMap arithmeticBalancedNegativeTwist curveAcyclicQuotientData

/-- Actual arithmetic determinant transport of the balanced sheaf map, on
exactly the chosen original finite-projective models. This does not assert a
new derived-RGamma identification or metric compatibility. -/
def arithmeticBalancedNegativeTwistLambda :
    arithmeticLambdaLine C (sheafTensor L (twistDown E.ι N))
      (sheafTensor_locallyRankOne L _ hL
        (locallyRankOne_twistDown E.ι N E.cartier hN)) ≃ₗ[𝓞 K]
    arithmeticLambdaLine C (twistDown E.ι (sheafTensor L N))
      (locallyRankOne_twistDown E.ι _ E.cartier (sheafTensor_locallyRankOne L N hL hN)) :=
  arithmeticLambdaIsoMap C _ _ (arithmeticBalancedNegativeTwist C E L N hL hN)

/-- The balanced original divisor insertion used by the negative-twist cube:
its supported term is the literal native quotient for L tensor N. -/
def arithmeticBalancedNegativeInsertion :
    (arithmeticLambdaLine C (sheafTensor L (twistDown E.ι N))
      (sheafTensor_locallyRankOne L _ hL
        (locallyRankOne_twistDown E.ι N E.cartier hN)) ⊗[𝓞 K]
      (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E (sheafTensor L N)
        (hN := sheafTensor_locallyRankOne L N hL hN)).lattice) ≃ₗ[𝓞 K]
    arithmeticLambdaLine C (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN) :=
  (TensorProduct.congr (arithmeticBalancedNegativeTwistLambda C E L N hL hN)
    (LinearEquiv.refl (𝓞 K) _)).trans
    (arithmeticInsertion C E (sheafTensor L N) (sheafTensor_locallyRankOne L N hL hN))
end ArithCoh.Deligne
