import RequestProject.Archimedean.ConormalAdjunctionNormalization
import RequestProject.Archimedean.SplitCotangentBaseChange
import RequestProject.Deligne.ExteriorBaseChange

/-!
# Base change of normalized conormal adjunction

This is the algebraic restriction law needed to glue the actual adjunction
map on the smooth complex fibre. Both base-changed arrows and their splitting
come from the original exact sequence. The dual determinant is transported by
the canonical exterior base-change map, preserving the coefficient-one wedge
normalization. The global comparison with the pulled-back arithmetic
`omegaAdj` remains a separate geometric construction.
-/

noncomputable section
open scoped TensorProduct
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Archimedean ArithCoh.Deligne
variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  {N M Q : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q] {n : ℕ}

/-- Extension of a dual determinant functional through the canonical
exterior base-change map. No target functional is chosen independently. -/
def dualExteriorExtension (b : Module.Basis (Fin n) R N)
    (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N)) :
    Module.Dual S (ExteriorAlgebra.exteriorPower S n (S ⊗[R] N)) :=
  let e := LinearEquiv.ofBijective (extBC (R := R) S n (M := N))
    (extBC_bijective_of_basis S n b)
  (LinearMap.liftBaseChange S ((Algebra.linearMap R S).comp φ)).comp e.symm.toLinearMap

lemma dualExteriorExtension_wedge (b : Module.Basis (Fin n) R N)
    (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N)) :
    dualExteriorExtension S b φ (exteriorPower.ιMulti S n (b.baseChange S)) =
      algebraMap R S (φ (exteriorPower.ιMulti R n b)) := by
  let e := LinearEquiv.ofBijective (extBC (R := R) S n (M := N))
    (extBC_bijective_of_basis S n b)
  have hw : exteriorPower.ιMulti S n (b.baseChange S) =
      e ((1 : S) ⊗ₜ[R] exteriorPower.ιMulti R n b) := by
    change exteriorPower.ιMulti S n (b.baseChange S) =
      extBC S n ((1 : S) ⊗ₜ[R] exteriorPower.ιMulti R n b)
    rw [extBC_tmul, one_smul]
    congr 1
    funext i
    exact Module.Basis.baseChange_apply S b i
  unfold dualExteriorExtension
  change (LinearMap.liftBaseChange S ((Algebra.linearMap R S).comp φ))
    (e.symm (exteriorPower.ιMulti S n (b.baseChange S))) = _
  rw [hw, LinearEquiv.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul]
  rfl

variable (f : N →ₗ[R] M) (b : Module.Basis (Fin n) R N)
  (g : M →ₗ[R] Q) (hExact : Function.Exact f g) (hg : Function.Surjective g)
  (q : Module.Basis (Fin 1) R Q) (e : M ≃ₗ[R] N × Q)
  (hf : ∀ x, e (f x) = (x, 0)) (he : ∀ x, g x = (e x).2)

/-- The base-changed adjunction uses the actual tensor extensions of both
arrows; exactness is derived from the transported splitting. -/
def tensorAdjunctionBaseChange :
    (Module.Dual S (ExteriorAlgebra.exteriorPower S n (S ⊗[R] N)) ⊗[S]
      ExteriorAlgebra.exteriorPower S (n + 1) (S ⊗[R] M)) ≃ₗ[S] (S ⊗[R] Q) :=
  conormalTensorAdjunction (f.baseChange S) (b.baseChange S) (g.baseChange S)
    (splitCotangentBaseChange_exact f g e hf he)
    (splitCotangentBaseChange_surjective g e he) (q.baseChange S)
    (splitCotangentBaseChange e)
    (splitCotangentBaseChange_injection f e hf)
    (splitCotangentBaseChange_quotient g e he)

/-- The normalized adjunction commutes with base change on every dual
functional and ambient determinant vector. This retains the SAME quotient
map and scalar, including arbitrary localization of the coefficient ring. -/
theorem tensorAdjunctionBaseChange_tmul
    (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N))
    (w : ExteriorAlgebra.exteriorPower R (n + 1) M) :
    tensorAdjunctionBaseChange S f b g q e hf he
      (dualExteriorExtension S b φ ⊗ₜ[S] extBC S (n + 1) ((1 : S) ⊗ₜ[R] w)) =
      (1 : S) ⊗ₜ[R] conormalTensorAdjunction f b g hExact hg q e hf he (φ ⊗ₜ[R] w) := by
  obtain ⟨y, rfl⟩ := (conormalWedgeEquiv f b g hExact hg q e hf he).surjective w
  obtain ⟨x, rfl⟩ := hg y
  rw [conormalWedgeEquiv_apply, conormalTensorAdjunction_lift,
    extBC_tmul, one_smul]
  have hw : (fun j : Fin (n + 1) =>
      ((1 : S) ⊗ₜ[R] ((Fin.snoc (fun i : Fin n => f (b i)) x : Fin (n + 1) → M) j) : S ⊗[R] M)) =
      (Fin.snoc (fun i : Fin n => (f.baseChange S ((b.baseChange S) i) : S ⊗[R] M))
        ((1 : S) ⊗ₜ[R] x) : Fin (n + 1) → S ⊗[R] M) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul]
  rw [hw]
  unfold tensorAdjunctionBaseChange
  rw [conormalTensorAdjunction_lift, dualExteriorExtension_wedge, LinearMap.baseChange_tmul]
  simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    IsScalarTower.algebraMap_smul]

end ArithCoh.Jorgenson.OmegaAdjKaehler
