import RequestProject.Deligne.LamBaseChange
import RequestProject.Deligne.MumfordTheta

/-!
# Base change of Deligne's pairing lines on a `P1Cover` (worker C, MT6d)

**General.**
* `BC.pairBC`: `S ⊗ Hom(A ⊗ B, C ⊗ D) ≃ Hom_S(A' ⊗ B', C' ⊗ D')` from base changes
  `S ⊗ A ≃ A'`, … (`homMap_isBaseChange` for the invertible `A ⊗ B`, `distribBaseChange`);
  `pairBC_tmul`: on generators it is `f ↦ f_S`.
* `P1Cover.prBC`: `S ⊗ ⟨L_a, L_t⟩ ≃ ⟨L_{1⊗a}, L_{1⊗t}⟩` on `C_S` (`pairDet` lines, through
  `lamBCEquiv`). The `C_S` side is written with `unitBC` of `1` and of `a t`.

Not yet: compatibility of `canonBiadd` with `prBC` (see the status doc for the reduction).
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.BC

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {A B C D : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [Module.Invertible R (A ⊗[R] B)]
  {A' B' C' D' : Type u} [AddCommGroup A'] [Module S A'] [AddCommGroup B'] [Module S B']
  [AddCommGroup C'] [Module S C'] [AddCommGroup D'] [Module S D']

/-- **Base change of a pairing line** `Hom(A ⊗ B, C ⊗ D)` along base changes of the four lines. -/
def pairBC (eA : S ⊗[R] A ≃ₗ[S] A') (eB : S ⊗[R] B ≃ₗ[S] B') (eC : S ⊗[R] C ≃ₗ[S] C')
    (eD : S ⊗[R] D ≃ₗ[S] D') :
    S ⊗[R] (A ⊗[R] B →ₗ[R] C ⊗[R] D) ≃ₗ[S] (A' ⊗[S] B' →ₗ[S] C' ⊗[S] D') :=
  haveI := Module.Invertible.instFinite (R := R) (M := A ⊗[R] B)
  haveI := Module.Invertible.instProjective (R := R) (M := A ⊗[R] B)
  (homMap_isBaseChange (TensorProduct.isBaseChange R (A ⊗[R] B) S)
      (TensorProduct.isBaseChange R (C ⊗[R] D) S)).equiv.trans
    (LinearEquiv.arrowCongr ((AlgebraTensorModule.distribBaseChange R S A B).trans
      (AlgebraTensorModule.congr eA eB)) ((AlgebraTensorModule.distribBaseChange R S C D).trans
      (AlgebraTensorModule.congr eC eD)))

lemma pairBC_tmul (eA : S ⊗[R] A ≃ₗ[S] A') (eB : S ⊗[R] B ≃ₗ[S] B') (eC : S ⊗[R] C ≃ₗ[S] C')
    (eD : S ⊗[R] D ≃ₗ[S] D') (f : A ⊗[R] B →ₗ[R] C ⊗[R] D) (a : A) (b : B) :
    pairBC S eA eB eC eD (1 ⊗ₜ f) (eA (1 ⊗ₜ a) ⊗ₜ eB (1 ⊗ₜ b)) =
      AlgebraTensorModule.congr eC eD
        (AlgebraTensorModule.distribBaseChange R S C D (1 ⊗ₜ f (a ⊗ₜ b))) := by
  simp only [pairBC, LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul,
    LinearEquiv.arrowCongr_apply]
  congr 2
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, show (AlgebraTensorModule.congr eA eB).symm (eA (1 ⊗ₜ a) ⊗ₜ eB (1 ⊗ₜ b)) =
      (1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b) by simp]
  rw [show (AlgebraTensorModule.distribBaseChange R S A B).symm ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) =
      (1 : S) ⊗ₜ (a ⊗ₜ b) by
    rw [LinearEquiv.symm_apply_eq]; simp [AlgebraTensorModule.distribBaseChange]]
  exact homMap_apply _ _ f (a ⊗ₜ b)

end ArithCoh.Deligne.BC

namespace ArithCoh.Deligne.P1Cover

open ArithCoh.Deligne.BC

variable {R : Type u} [CommRing R] (C : P1Cover R) (S : Type u) [CommRing S] [Algebra R S]
  [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] [Nontrivial S]
  [PreconnectedSpace (PrimeSpectrum S)]

/-- **Base change of Deligne's pairing line** `⟨L_a, L_t⟩ = pairDet (L 1) (L a) (L t) (L (a t))`
on `C_S`, from `lamBCEquiv` on the four lines. -/
def prBC (a t : C.A01ˣ) :
    S ⊗[R] C.pr a t ≃ₗ[S] pairDet ((C.baseChange S).L (C.unitBC S 1))
      ((C.baseChange S).L (C.unitBC S a)) ((C.baseChange S).L (C.unitBC S t))
      ((C.baseChange S).L (C.unitBC S (a * t))) :=
  haveI := cbun_lam_tensor_invertible (C.L a) (C.L t)
  pairBC (A := (C.L a).lam) (B := (C.L t).lam) S (C.lamBCEquiv S a) (C.lamBCEquiv S t) (C.lamBCEquiv S (a * t)) (C.lamBCEquiv S 1)

end ArithCoh.Deligne.P1Cover
