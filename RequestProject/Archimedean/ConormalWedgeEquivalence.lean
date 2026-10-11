import RequestProject.Archimedean.ConormalWedgeDescent
import RequestProject.Archimedean.TopExteriorBasisCoordinate
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Pi

/-! The uniquely descended literal conormal wedge is an isomorphism when the
quotient has rank one. A splitting is used only to prove bijectivity; the
underlying adjunction map remains the independently defined quotient map. -/

noncomputable section
namespace ArithCoh.Archimedean
variable {R N M Q : Type*} [CommRing R]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] {n : ℕ}
  (f : N →ₗ[R] M) (b : Module.Basis (Fin n) R N)
  (g : M →ₗ[R] Q) (hExact : Function.Exact f g) (hg : Function.Surjective g)
  (q : Module.Basis (Fin 1) R Q) (e : M ≃ₗ[R] N × Q)
  (hf : ∀ x, e (f x) = (x, 0)) (he : ∀ x, g x = (e x).2)

 def conormalAdaptedBasis : Module.Basis (Fin (n + 1)) R M :=
  ((b.prod q).map e.symm).reindex finSumFinEquiv

include hf in
 theorem conormalAdaptedBasis_castSucc (j : Fin n) :
    conormalAdaptedBasis b q e j.castSucc = f (b j) := by
  simp only [conormalAdaptedBasis, Module.Basis.reindex_apply,
    finSumFinEquiv_symm_apply_castSucc, Module.Basis.map_apply,
    Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
  exact e.symm_apply_eq.mpr (hf (b j)).symm

 theorem conormalAdaptedBasis_last :
    conormalAdaptedBasis b q e (Fin.last n) = e.symm (0, q 0) := by
  simp only [conormalAdaptedBasis, Module.Basis.reindex_apply,
    finSumFinEquiv_symm_last, Module.Basis.map_apply,
    Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]

include q e hf he in
 theorem conormalWedgeDescent_bijective :
    Function.Bijective (conormalWedgeDescent f b g hExact hg) := by
  let B := conormalAdaptedBasis b q e
  let E : Q ≃ₗ[R] ExteriorAlgebra.exteriorPower R (n + 1) M :=
    (q.equivFun.trans (LinearEquiv.funUnique (Fin 1) R R)).trans
      (topExteriorBasisCoordinate B).symm
  have hv : Fin.snoc (fun j => f (b j)) (e.symm (0, q 0)) = B := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.snoc_last]
      exact (conormalAdaptedBasis_last b q e).symm
    · rw [Fin.snoc_castSucc]
      exact (conormalAdaptedBasis_castSucc f b q e hf k).symm
  have hE : E (q 0) = exteriorPower.ιMulti R (n + 1) B := by
    change (topExteriorBasisCoordinate B).symm
      (LinearEquiv.funUnique (Fin 1) R R (q.equivFun (q 0))) = _
    have hq : LinearEquiv.funUnique (Fin 1) R R (q.equivFun (q 0)) = 1 := by
      change q.equivFun (q 0) 0 = 1
      simp only [Module.Basis.equivFun_self, ite_true]
    rw [hq]
    exact topExteriorBasisCoordinate_symm_one B
  have hlift : g (e.symm (0, q 0)) = q 0 := by
    rw [he]
    exact congrArg Prod.snd (e.apply_symm_apply (0, q 0))
  have hmap : conormalWedgeDescent f b g hExact hg = E.toLinearMap := by
    apply q.ext
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    calc
      conormalWedgeDescent f b g hExact hg (q 0) =
          conormalWedgeDescent f b g hExact hg (g (e.symm (0, q 0))) :=
        congrArg (conormalWedgeDescent f b g hExact hg) hlift.symm
      _ = exteriorPower.ιMulti R (n + 1) (Fin.snoc (fun j => f (b j))
          (e.symm (0, q 0))) := conormalWedgeDescent_apply f b g hExact hg _
      _ = E (q 0) := by rw [hv, hE]
  rw [hmap]
  exact E.bijective

 def conormalWedgeEquiv : Q ≃ₗ[R] ExteriorAlgebra.exteriorPower R (n + 1) M :=
  LinearEquiv.ofBijective (conormalWedgeDescent f b g hExact hg)
    (conormalWedgeDescent_bijective f b g hExact hg q e hf he)

 theorem conormalWedgeEquiv_apply (x : M) :
    conormalWedgeEquiv f b g hExact hg q e hf he (g x) =
      exteriorPower.ιMulti R (n + 1) (Fin.snoc (fun j => f (b j)) x) :=
  conormalWedgeDescent_apply f b g hExact hg x

end ArithCoh.Archimedean
