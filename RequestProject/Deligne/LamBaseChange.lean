import RequestProject.Deligne.P1CoverBaseChange
import RequestProject.Deligne.BaseChangeHom
import RequestProject.Deligne.UniversalModel

/-!
# `λ(L_u)` commutes with base change on a `P1Cover` (worker C, MT6c)

**General** (every `P1Cover` over a connected nontrivial `R`, every `R → S` with `S` connected
nontrivial).

* `BC.bcDetEquiv`: B's `bcDet` as `S ⊗ det Cx ≃ det Cx_S` (`bcDetL_isBaseChange`).
* `flat_A01`: `A₀₁ ≃ R[x^±]^d` is flat.
* `cech_L_baseChange`: the base-changed Čech complex of `L_u` is that of `L_{1⊗u}` on `C_S`.
* `L_model_baseChange`: the base-changed window model is a model of it (`baseChange_of_flat`,
  `cech2_baseChange`).
* `lamBCModel`: `modelIso` from it to the window model of `C_S`.
* **`lamBCEquiv`**: `S ⊗ λ(L_u) ≃ λ(L_{1⊗u})`, `lamBCEquiv_tmul`: `1 ⊗ φ ↦ modelIso (bcDet φ)`.
  (Independence of the chosen models, via `modelIso_baseChange`, is not restated here.)
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.BC

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {P0 P1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1]
  [Module R P1] [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1]
  [Module.Projective R P1] {p0 p1 : ℕ}

/-- B's `bcDet` as an equivalence `S ⊗ det Cx ≃ det Cx_S`. -/
def bcDetEquiv :
    S ⊗[R] detCx (R := R) P0 P1 p0 p1 ≃ₗ[S] detCx (R := S) (S ⊗[R] P0) (S ⊗[R] P1) p0 p1 :=
  (bcDetL_isBaseChange (R := R) (S := S) (P0 := P0) (P1 := P1) (p0 := p0) (p1 := p1)).equiv

lemma bcDetEquiv_tmul (φ : detCx (R := R) P0 P1 p0 p1) :
    bcDetEquiv S (1 ⊗ₜ φ) = bcDet S φ := by
  rw [bcDetEquiv, IsBaseChange.equiv_tmul, one_smul, bcDetL_apply]

end ArithCoh.Deligne.BC

namespace ArithCoh.Deligne.P1Cover

open ArithCoh.Deligne.BC

variable {R : Type u} [CommRing R] (C : P1Cover R) (S : Type u) [CommRing S] [Algebra R S]
  [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] [Nontrivial S]
  [PreconnectedSpace (PrimeSpectrum S)]

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] [Nontrivial S]
  [PreconnectedSpace (PrimeSpectrum S)] in
instance flat_A01 : Module.Flat R C.A01 := Module.Flat.of_linearEquiv C.e01

/-- The base-changed Čech complex of `L_u` is the Čech complex of `L_{1 ⊗ u}` on `C_S`. -/
lemma cech_L_baseChange (u : C.A01ˣ) :
    cech2 ((C.L u).r0.baseChange S) ((C.L u).r1.baseChange S) =
      cech2 ((C.baseChange S).L (C.unitBC S u)).r0 ((C.baseChange S).L (C.unitBC S u)).r1 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, c⟩ := x
  rw [cech2_apply]
  show _ = ((C.baseChange S).L (C.unitBC S u)).r1 c - ((C.baseChange S).L (C.unitBC S u)).r0 a
  congr 1
  · induction c using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul s c =>
      show (s ⊗ₜ[R] ((u : C.A01) * C.ρ1 c) : S ⊗[R] C.A01) =
        ((1 : S) ⊗ₜ[R] (u : C.A01)) * (s ⊗ₜ[R] C.ρ1 c)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The base change of the window model of `L_u` is a model of the Čech complex of `L_{1 ⊗ u}`
on `C_S` (flat Čech base change: `A₀₁` is free over `R`). -/
theorem L_model_baseChange (u : C.A01ˣ) :
    IsQIso ((C.L u).dP.baseChange S)
      (cech2 ((C.baseChange S).L (C.unitBC S u)).r0 ((C.baseChange S).L (C.unitBC S u)).r1)
      ((TensorProduct.prodRight R S S (C.L u).M0 (C.L u).M1).toLinearMap ∘ₗ
        (C.L u).u0.baseChange S)
      ((LinearEquiv.refl S (S ⊗[R] C.A01)).toLinearMap ∘ₗ (C.L u).u1.baseChange S) :=
  haveI : Module.Flat R (C.L u).M01 := C.flat_A01
  (((C.L u).model.baseChange_of_flat S)).comp (isQIso_of_iso _ _ (by
    rw [cech2_baseChange, ← cech_L_baseChange]; rfl))

/-- The comparison of the base-changed window model with the window model of `C_S`. -/
def lamBCModel (u : C.A01ˣ) :
    detCx (R := S) (S ⊗[R] (C.L u).P0) (S ⊗[R] (Fin (C.L u).n → R)) (C.L u).p0 (C.L u).n ≃ₗ[S]
      ((C.baseChange S).L (C.unitBC S u)).lam :=
  haveI := (C.L u).fP0
  haveI := (C.L u).pP0
  haveI := ((C.baseChange S).L (C.unitBC S u)).fP0
  haveI := ((C.baseChange S).L (C.unitBC S u)).pP0
  modelIso (C.L_model_baseChange S u) ((C.baseChange S).L (C.unitBC S u)).model
    ((C.L u).hP0.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin (C.L u).n))).baseChange S)
    ((C.baseChange S).L (C.unitBC S u)).hP0 (hasRank_of_basis (Pi.basisFun S _))

/-- **`λ` commutes with base change**: `S ⊗ λ(L_u) ≃ λ(L_{1⊗u})` on `C_S`. It is B's `bcDet`
(a base change, `bcDetL_isBaseChange`) followed by `modelIso` from the base-changed window model
to the window model of `C_S`. -/
def lamBCEquiv (u : C.A01ˣ) : S ⊗[R] (C.L u).lam ≃ₗ[S] ((C.baseChange S).L (C.unitBC S u)).lam :=
  haveI := (C.L u).fP0
  haveI := (C.L u).pP0
  (bcDetEquiv S (P0 := (C.L u).P0) (P1 := Fin (C.L u).n → R) (p0 := (C.L u).p0)
    (p1 := (C.L u).n)).trans (C.lamBCModel S u)

lemma lamBCEquiv_tmul (u : C.A01ˣ) (φ : (C.L u).lam) :
    haveI := (C.L u).fP0
    haveI := (C.L u).pP0
    C.lamBCEquiv S u (1 ⊗ₜ φ) = C.lamBCModel S u (bcDet S φ) :=
  haveI := (C.L u).fP0
  haveI := (C.L u).pP0
  congrArg (C.lamBCModel S u) (bcDetEquiv_tmul (R := R) S (P0 := (C.L u).P0)
    (P1 := Fin (C.L u).n → R) (p0 := (C.L u).p0) (p1 := (C.L u).n) φ)

end ArithCoh.Deligne.P1Cover
