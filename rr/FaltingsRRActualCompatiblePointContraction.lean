import FaltingsRRActualCompatibleExtensionCohomology
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiveTermNaturality

/-! CHECKED COMPONENT SOURCE. Two literal degree/naturality identities for
appending the compatible-extension calculation to the already FIXED
originalArithmeticExteriorToPointLambda, without changing its local cores. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension

 theorem lineDegree_rewrite
    {V W P : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup P] [Module ℂ P]
    {n m n' m' : ℕ} (hn : n=n') (hm : m=m')
    (a : Module.Basis (Fin n) ℂ V) (b : Module.Basis (Fin m) ℂ W)
    (a' : Module.Basis (Fin n') ℂ V) (b' : Module.Basis (Fin m') ℂ W)
    (e : DetLine n' m' V W ≃ₗ[ℂ] P) :
    (show DetLine n m V W ≃ₗ[ℂ] P from by rw [hn,hm]; exact e) =
      (lineDegree a b).trans ((lineDegree a' b').symm.trans e) := by
  subst n' m'
  change e = (lineDegree a b).trans ((lineDegree a b).symm.trans e)
  rw [← LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.refl_trans]

 theorem topLineVector_transport
    {V W V' W' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W'] [Module ℂ W'] {n m : ℕ}
    (a : Module.Basis (Fin n) ℂ V) (b : Module.Basis (Fin m) ℂ W)
    (e0 : V ≃ₗ[ℂ] V') (e1 : W ≃ₗ[ℂ] W') :
    cohomologyExteriorTransport e0 e1 (topLineVector a b) =
      topLineVector (a.map e0) (b.map e1) := by
  rw [topLineVector_tmul, topLineVector_tmul, cohomologyExteriorTransport_tmul,
    topExteriorTransport_topDetVector]
  congr 1
  apply topDetVector_linearMap_ext (b.map e1)
  simp only [LinearEquiv.dualMap_apply, LinearEquiv.coe_coe, topCoordinate_topDetVector]
  rw [← topExteriorTransport_topDetVector, LinearEquiv.symm_apply_apply,
    topCoordinate_topDetVector]

 theorem lineDegree_detLineMap
    {V W V' W' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W'] [Module ℂ W'] {n m : ℕ}
    (a : Module.Basis (Fin n) ℂ V) (b : Module.Basis (Fin m) ℂ W)
    (e0 : V ≃ₗ[ℂ] V') (e1 : W ≃ₗ[ℂ] W') :
    (lineDegree a b).trans (cohomologyExteriorTransport e0 e1) =
      (detLineMap e0 e1).trans (lineDegree (a.map e0) (b.map e1)) := by
  apply LinearEquiv.ext
  intro x
  conv_lhs => rw [← detLineVector_reconstruct a b x]
  conv_rhs => rw [← detLineVector_reconstruct a b x]
  simp only [map_smul, LinearEquiv.trans_apply]
  congr 1
  rw [detLineMap_detLineVector]
  exact topLineVector_transport a b e0 e1

end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
