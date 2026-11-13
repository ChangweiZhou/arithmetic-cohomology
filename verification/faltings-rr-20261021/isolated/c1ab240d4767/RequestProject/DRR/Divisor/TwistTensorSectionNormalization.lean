/- Private accepted-source import compatibility cut; declaration bodies unchanged. Source-only pending a source-bound receipt. -/
import RequestProject.DRR.Divisor.TwistTensorCore
import RequestProject.SerreLambda.SheafTensorSectionCore

/-!
# Literal multiplication formula of the existing DRR ideal-tensor-to-kernel iso

The previously proved DRR.Divisor.twistDownIdealTensorIso was
constructed from the original sheaf tensor, a kernel-valued
multiplication on PRESHEAVES, and the sheafification adjunction.
It is not enough for Faltings to know it is an isomorphism:
the exact effect on original Cartier GENERATORS is needed.

This module identifies the actual forward map on a pure
SHEAF tensor inserted by the original sheafification unit.
Its composite with the real insertion-kernel inclusion
is exactly multiplication by the original immersion ideal:
  (twistDownIdealTensorIso.hom ≫ kernel.ι(unit_N))
       (sheafTensorSection _ _ W (a⊗b))
   = immersionIdealInclusion(a) • b.
Here the left side is a genuine O_X-module SHEAF map, not
merely a linear equivalence of chart rings. The proof uses
the actual sheafification-adjunction triangle identity,
the already proved idealMulKernel_comp_ι, and the actual
twistDownUnitIso inclusion compatibility.

The formula is valid on every original open, does not
assume an affine chart, and does not presume flatness of
any relative finite double. It supplies the missing
NORMALIZATION of the DRR half of the Faltings inclusion
square. No Lean/Lake compilation/CI. Source U only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X D : Scheme.{0}} (ι : D ⟶ X)
  (N : X.Modules)

set_option quotPrecheck false in
local notation "η" f => (Scheme.Modules.pullbackPushforwardAdjunction f).unit

/-- The canonical source-level identification
twistDown(unit)≅immersionIdealSheaf carries the
genuine kernel inclusion to the literal original
structure-sheaf ideal inclusion. -/
theorem twistDownUnitIso_comp_inclusion :
    (twistDownUnitIso ι).hom ≫
      immersionIdealInclusion ι =
    kernel.ι ((η ι).app (SheafOfModules.unit X.ringCatSheaf)) := by
  let u := (η ι).app (SheafOfModules.unit X.ringCatSheaf)
  let e := (Scheme.Modules.pushforward ι).map (pullbackUnitIso' ι).hom
  have he : u ≫ e = structureSheafMap ι := unit_app_unit_comp ι
  change ((kernelCompMono u e).symm ≪≫ kernelIsoOfEq he).hom ≫
    kernel.ι (structureSheafMap ι) = kernel.ι u
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    kernelIsoOfEq_hom_comp_ι, kernelCompMono_inv, kernel.lift_ι]

/-- Under the REAL sheafification adjunction, the
DRR twistDownTensorIso is the original sectionwise
idealMulKernel morphism. This statement rules out
a hidden unit multiplier introduced by sheafification. -/
theorem twistDownTensorIso_homEquiv (hN : LocallyRankOne N) :
    sheafTensorHomEquiv
      (twistDown ι (SheafOfModules.unit X.ringCatSheaf))
      N (twistDown ι N)
      (twistDownTensorIso ι N hN).hom =
    idealMulKernel ι N := by
  let A := PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)
  change A.homEquiv _ _
    ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
      (idealMulKernel ι N) ≫ A.counit.app (twistDown ι N)) =
    idealMulKernel ι N
  exact (A.homEquiv _ (twistDown ι N)).apply_symm_apply (idealMulKernel ι N)

/-- For EVERY actual original open W, the DRR sheaf tensor
of the ideal with N acts by literal multiplication after
the insertion kernel is included in N. -/
theorem twistDownTensorIso_section_mul
    (hN : LocallyRankOne N) (W : X.Opens)
    (a : Γ(twistDown ι (SheafOfModules.unit X.ringCatSheaf),W))
    (b : Γ(N,W)) :
    (((twistDownTensorIso ι N hN).hom ≫
        kernel.ι ((η ι).app N)).app W)
      (sheafTensorSection
        (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W
        (a ⊗ₜ[Γ(X,W)] b)) =
    (show Γ(X,W) from
      (kernel.ι ((η ι).app (SheafOfModules.unit X.ringCatSheaf))).app W a) • b := by
  have hAdj := sheafTensorSection_post (twistDownTensorIso ι N hN).hom
    W (a ⊗ₜ[Γ(X,W)] b)
  rw [twistDownTensorIso_homEquiv ι N hN] at hAdj
  have hComp := congrArg
      (fun f => f.app (op W) (a ⊗ₜ[Γ(X,W)] b))
      (idealMulKernel_comp_ι ι N)
  change ((kernel.ι ((η ι).app N)).app W)
    (((idealMulKernel ι N).app (op W)) (a ⊗ₜ[Γ(X,W)] b)) =
    (idealMulPresheaf ι N).app (op W) (a ⊗ₜ[Γ(X,W)] b) at hComp
  calc
    _ = (kernel.ι ((η ι).app N)).app W
      (((idealMulKernel ι N).app (op W)) (a ⊗ₜ[Γ(X,W)] b)) := by
        change (kernel.ι ((η ι).app N)).app W
          ((twistDownTensorIso ι N hN).hom.app W
            (sheafTensorSection
              (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W
                (a ⊗ₜ[Γ(X,W)] b))) = _
        exact congrArg ((kernel.ι ((η ι).app N)).app W) hAdj
    _ = (idealMulPresheaf ι N).app (op W) (a ⊗ₜ[Γ(X,W)] b) := hComp
    _ = _ := idealMulPresheaf_tmul ι N W a b

/-- The actual immersion ideal is the FIRST tensor factor
of DRR.Divisor.twistDownIdealTensorIso. After its actual
insertion-kernel inclusion, the pure tensor a⊗b maps
to the original sectionwise multiplication
(immersionIdealInclusion a)•b.
The O_X-module sheaf map is exactly normalized. -/
theorem twistDownIdealTensorIso_section_mul
    (hN : LocallyRankOne N) (W : X.Opens)
    (a : Γ(immersionIdealSheaf ι,W)) (b : Γ(N,W)) :
    (((twistDownIdealTensorIso ι N hN).hom ≫
        kernel.ι ((η ι).app N)).app W)
      (sheafTensorSection (immersionIdealSheaf ι) N W
        (a ⊗ₜ[Γ(X,W)] b)) =
    (show Γ(X,W) from (immersionIdealInclusion ι).app W a) • b := by
  let e := twistDownUnitIso ι
  have hMap := sheafTensorSection_map e.inv (𝟙 N) W a b
  change (((twistDownTensorIso ι N hN).hom ≫ kernel.ι ((η ι).app N)).app W)
    ((sheafTensorMap e.inv (𝟙 N)).app W
      (sheafTensorSection (immersionIdealSheaf ι) N W
        (a ⊗ₜ[Γ(X,W)] b))) = _
  rw [hMap]
  change (((twistDownTensorIso ι N hN).hom ≫ kernel.ι ((η ι).app N)).app W)
    (sheafTensorSection (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W
      (e.inv.app W a ⊗ₜ[Γ(X,W)] b)) = _
  rw [twistDownTensorIso_section_mul ι N hN]
  have he := congrArg (fun f => e.inv ≫ f) (twistDownUnitIso_comp_inclusion ι)
  change e.inv ≫ (e.hom ≫ immersionIdealInclusion ι) =
    e.inv ≫ kernel.ι ((η ι).app (SheafOfModules.unit X.ringCatSheaf)) at he
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at he
  have ha := congrArg (fun f => f.app W a) he
  exact congrArg (fun z : Γ(X,W) => z • b) ha.symm

end ArithCoh.DRR.Divisor
