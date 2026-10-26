import RequestProject.TwistGeneration.NativeZeroIdealTensorCore
import RequestProject.DRR.Divisor.TwistTensorSectionNormalization
import RequestProject.SerreLambda.SheafTensorFrameCoordinatesCore

/-! SOURCE ONLY / UNCOMPILED. The original native section-zero ideal gives
an isomorphism from the original insertion kernel to O. Its inverse followed
by the ORIGINAL insertion arrow is exactly the original unit-to-line map.
This records the normalization which an unnormalized line isomorphism alone
would not supply. No equation of maps is a hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem originalFrame_hom_coordinates {X : Scheme.{0}} {F : X.Modules}
    {ι : Type} (U : ι → X.Opens) (A : ∀ j, ModuleTrivialOn F (U j))
    (hU : (⨆ j, U j) = ⊤) (j : ι) (W : X.Opens) (hW : W ≤ U j)
    (z : Γ(chartModule U (lineFrameCocycle U A), W)) :
    (A j).e W hW ((lineFrameIso U A hU).hom.app W z) =
      chartSections (lineFrameCocycle U A) j hW z := by
  have h := SerreLambda.lineFrameIso_inv_coordinates U A hU j W hW
    ((lineFrameIso U A hU).hom.app W z)
  have hi := congrArg (fun f => f.app W z) (lineFrameIso U A hU).hom_inv_id
  change (lineFrameIso U A hU).inv.app W ((lineFrameIso U A hU).hom.app W z) = z at hi
  rw [hi] at h
  exact h.symm

/-- A map out of the actual structure module is multiplication by its actual
section at one. Restriction and the actual O-linear action fix the scalar. -/
theorem originalUnitMap_section {X : Scheme.{0}} (L : X.Modules)
    (a : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ L) (W : X.Opens) (r : Γ(X, W)) :
    Scheme.Modules.Hom.app a W r = r • moduleRes L le_top (Scheme.Modules.Hom.app a ⊤ (1 : Γ(X, ⊤))) := by
  have hn := moduleHom_res a (le_top : W ≤ ⊤) (1 : Γ(X, ⊤))
  have h1 : moduleRes (SheafOfModules.unit X.ringCatSheaf)
      (le_top : W ≤ ⊤) (1 : Γ(X, ⊤)) = (1 : Γ(X, W)) := by
    change (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom 1 = 1
    exact map_one _
  rw [hn, h1]
  have hs := Scheme.Modules.Hom.app_smul a r
    (show Γ(SheafOfModules.unit X.ringCatSheaf, W) from (1 : Γ(X, W)))
  have hr : (r • (1 : Γ(X, W)) : Γ(SheafOfModules.unit X.ringCatSheaf, W)) = r :=
    mul_one r
  rw [hr] at hs
  exact hs

section Native
variable {X : Scheme.{0}} [X.IsSeparated] [IsIntegral X]
  (L : X.Modules) (hL : LocallyRankOne L)
  (U : FiniteAffineCover X) (A : LineBundleAtlas L U)
  (a : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ L)
  (ha : Scheme.Modules.Hom.app a ⊤ (1 : Γ(X, ⊤)) ≠ 0)
local notation "s" => Scheme.Modules.Hom.app a ⊤ (1 : Γ(X, ⊤))
local notation "j" => finiteFrameSectionZeroImmersion L U A s
local notation "I" => immersionIdealSheaf j
local notation "gA" => lineFrameCocycle U.U A
local notation "gU" => lineFrameCocycle U.U (fun i => unitFrame (U.U i))
local instance : IsClosedImmersion j := finiteFrameSectionZeroImmersion_isClosed L U A s

/-- The inverse-cocycle cancellation, with the original zero-ideal map and
literal ideal-first tensor-to-kernel iso. This keeps the original insertion. -/
def originalNativeSectionKernelIso : twistDown j L ≅ SheafOfModules.unit X.ringCatSheaf :=
  (twistDownIdealTensorIso j L hL).symm ≪≫
    sheafTensorIso (inverseLineNativeZeroIdealIso L U A s hL ha).symm
      (lineFrameIso U.U A U.covers).symm ≪≫
    chartTensorIso (g'' := gU) (g := cocycleInv gA) (g' := gA)
      (fun i k => by
        rw [unitFrameCocycle_transition, mul_comm, cocycle_mul_inv_transition]) U.covers ≪≫
    lineFrameIso U.U (fun i => unitFrame (U.U i)) U.covers

private theorem originalNativeSectionKernelIso_coordinates
    (i : U.ι) (W : X.Opens) (hW : W ≤ U.U i)
    (t : Γ(I, W)) (z : Γ(L, W)) :
    (originalNativeSectionKernelIso L hL U A a ha).hom.app W
      ((twistDownIdealTensorIso j L hL).hom.app W
        (sheafTensorSection I L W (t ⊗ₜ[Γ(X, W)] z))) =
      chartSections (cocycleInv gA) i hW
        ((inverseLineNativeZeroIdealIso L U A s hL ha).inv.app W t) *
      (A i).e W hW z := by
  let eI := inverseLineNativeZeroIdealIso L U A s hL ha
  let eL := lineFrameIso U.U A U.covers
  let eU := lineFrameIso U.U (fun i => unitFrame (U.U i)) U.covers
  let J := twistDownIdealTensorIso j L hL
  have hJ : J.inv.app W (J.hom.app W (sheafTensorSection I L W (t ⊗ₜ[Γ(X, W)] z))) =
      sheafTensorSection I L W (t ⊗ₜ[Γ(X, W)] z) := by
    change ((J.hom ≫ J.inv).app W) _ = _
    rw [J.hom_inv_id]
    rfl
  change eU.hom.app W
      ((chartTensorIso (g'' := gU) (g := cocycleInv gA) (g' := gA) _ U.covers).hom.app W
        ((sheafTensorMap eI.inv eL.inv).app W (J.inv.app W (J.hom.app W _)))) = _
  rw [hJ, sheafTensorSection_map, chartTensorIso_section]
  change (unitFrame (U.U i)).e W hW (eU.hom.app W _) = _
  refine (originalFrame_hom_coordinates U.U (fun i => unitFrame (U.U i)) U.covers
    i W hW _).trans ?_
  simp only [chartSections_apply, chartSecMul_apply, map_mul]
  change chartSections (cocycleInv gA) i hW (eI.inv.app W t) *
    chartSections gA i hW (eL.inv.app W z) = _
  rw [SerreLambda.lineFrameIso_inv_coordinates]
  rfl

/-- Exact original-map identity. Unlike a cancellation of Picard classes, it
fixes the section and hence the finite cokernel and its generic determinant. -/
theorem originalNativeSectionKernelIso_insertion :
    (originalNativeSectionKernelIso L hL U A a ha).inv ≫ (insertionSequence j L).f = a := by
  let e := originalNativeSectionKernelIso L hL U A a ha
  let eI := inverseLineNativeZeroIdealIso L U A s hL ha
  let J := twistDownIdealTensorIso j L hL
  have hlocal (i : U.ι) (W : X.Opens) (hW : W ≤ U.U i) (r : Γ(X, W)) :
      (insertionSequence j L).f.app W (e.inv.app W r) = Scheme.Modules.Hom.app a W r := by
    let v := (chartSections (cocycleInv gA) i hW).symm 1
    let t := eI.hom.app W v
    let z := ((A i).e W hW).symm r
    let b := J.hom.app W (sheafTensorSection I L W (t ⊗ₜ[Γ(X, W)] z))
    have ht : eI.inv.app W t = v :=
      congrArg (fun f => f.app W v) eI.hom_inv_id
    have hb : e.hom.app W b = r := by
      rw [originalNativeSectionKernelIso_coordinates L hL U A a ha i W hW t z, ht]
      simp only [v, z, LinearEquiv.apply_symm_apply, one_mul]
    have hinv : e.inv.app W r = b := by
      rw [← hb]
      exact congrArg (fun f => f.app W b) e.hom_inv_id
    rw [hinv]
    have hi := inverseLineToNativeZeroIdeal_app_inclusion L U A s i W hW v
    change (immersionIdealInclusion j).app W t = _ at hi
    rw [LinearEquiv.apply_symm_apply, one_mul] at hi
    change ((J.hom ≫ (insertionSequence j L).f).app W)
      (sheafTensorSection I L W (t ⊗ₜ[Γ(X, W)] z)) = _
    refine (twistDownIdealTensorIso_section_mul j L hL W t z).trans ?_
    rw [hi, originalUnitMap_section L a W r]
    apply ((A i).e W hW).injective
    simp only [map_smul, z, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_comm]
  apply Scheme.Modules.hom_ext
  intro W
  ext r
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨L.presheaf, L.isSheaf⟩
    (fun i => W ⊓ U.U i) W (fun _ => homOfLE inf_le_left)
    (chartMap_cover U.U U.covers W) _ _ (fun i => ?_)
  have h1 := moduleHom_res ((originalNativeSectionKernelIso L hL U A a ha).inv ≫
    (insertionSequence j L).f) (inf_le_left : W ⊓ U.U i ≤ W) r
  have h2 := moduleHom_res a (inf_le_left : W ⊓ U.U i ≤ W) r
  refine h1.trans (Eq.trans ?_ h2.symm)
  exact hlocal i (W ⊓ U.U i) inf_le_right _
end Native
end ArithCoh.Faltings.RiemannRochConstruction
