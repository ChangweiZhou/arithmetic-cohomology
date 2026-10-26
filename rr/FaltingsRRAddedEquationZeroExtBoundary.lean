import FaltingsRRAddedEquationCartierClass
import RequestProject.SerreLambda.RegularSequenceTopExt
import RequestProject.SerreLambda.RegularSequenceAllCodimensions
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
noncomputable section
open CategoryTheory CategoryTheory.Abelian
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RRExtraEquation
variable {B : Type*} [CommRing B]

run_cmd do
  let h ← IO.getStderr
  h.putStrLn "ADDED: c=0 actual boundary imports complete"
  h.flush
section ZeroCodimension
variable (F0 : Fin 1 → B) (hF0 : RegularEquationFamily 1 F0)

/-- Codimension zero is the actual quotient-by-empty-ideal unit, not an
omitted base case or a wrong positive-codimension Ext receiver. -/
private theorem zeroTopSyzygyHom_projection :
    syzygyProjection F0 hF0 0 ≫
      ModuleCat.ofHom (zeroEquationQuotientEquiv (oldEquations F0)).toLinearMap =
    equationTopSyzygyHomEquiv F0 hF0 ((equationTopHomEquiv B 1).symm 1) := by
  have hφ : (equationTopHomEquiv B 1).symm 1 = (equationTopEquiv B 1).toLinearMap := by
    apply (equationTopHomEquiv B 1).injective
    rw [LinearEquiv.apply_symm_apply, equationTopHomEquiv_apply]
    exact (equationTopEquiv_generator B 1).symm
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change zeroEquationQuotientEquiv (oldEquations F0)
      (boundaryToOldQuotient F0 hF0 z) =
    ((equationTopHomEquiv B 1).symm 1) ((equationTopImageEquiv F0 hF0).symm z)
  obtain ⟨⟨x,y⟩,rfl⟩ := (equationTopImageEquiv F0 hF0).surjective z
  rw [LinearEquiv.symm_apply_apply, hφ]
  change zeroEquationQuotientEquiv (oldEquations F0)
    (boundaryToOldQuotient F0 hF0 ((equationDifferential F0 0).rangeRestrict (x,y))) = y
  rw [boundaryToOldQuotient_boundary]
  exact zeroEquationQuotientEquiv_mk (oldEquations F0) y

/-- The c=0, N=1 added-equation boundary carries the existing Ext^0 unit
onto the existing Ext^1 generator with coefficient +1. This is still only
an ambient module equation, not the global P1 residue theorem. -/
theorem cartierTopExtGenerator_boundary_zero :
    (cartierRow_shortExact F0 hF0).extClass.comp
      (equationZeroExtGenerator (oldEquations F0)) (add_zero 1) =
    equationTopExtGenerator F0 hF0 := by
  rw [← appendedBoundaryClass_eq_cartier F0 hF0]
  change ((equationResolutionRow_shortExact F0 hF0 0).extClass.comp
    (Ext.mk₀ (syzygyProjection F0 hF0 0)) (add_zero 1)).comp
      (Ext.mk₀ (ModuleCat.ofHom
        (zeroEquationQuotientEquiv (oldEquations F0)).toLinearMap)) (add_zero 1) = _
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    zeroTopSyzygyHom_projection F0 hF0]
  change (equationResolutionRow_shortExact F0 hF0 0).extClass.comp
      (Ext.mk₀ (equationTopSyzygyHomEquiv F0 hF0
        ((equationTopHomEquiv B 1).symm 1))) (add_zero 1) =
    ((Ext.mk₀ (𝟙 _)).comp
      (equationResolutionRow_shortExact F0 hF0 0).extClass (zero_add 1)).comp
        (Ext.mk₀ (equationTopSyzygyHomEquiv F0 hF0
          ((equationTopHomEquiv B 1).symm 1))) (add_zero 1)
  rw [Ext.mk₀_id_comp]

end ZeroCodimension
end ArithCoh.Faltings.RRExtraEquation
open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RRExtraEquation.cartierTopExtGenerator_boundary_zero] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
