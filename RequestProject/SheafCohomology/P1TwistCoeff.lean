module

public import RequestProject.SheafCohomology.CoeffModule
public import RequestProject.SheafCohomology.P1SheafArithmetic

/-!
# Round 4A, part IV: genuine coefficient sheaves `O(n) ⊗_R M` on `ℙ¹_R`

For a finite projective `R`-module `M` we construct the actual sheaf of `𝒪`-modules

  `P1TwistCoeff R n M := Hom_R(M^∨, O(n))`     (`M^∨ = Hom_R(M, R)`)

on `Proj R[X₀,X₁]` (`coeffModule` of `CoeffModule.lean`, applied to `O(n)` with `R` acting by the
constant functions).  Its sections over any open `W` are `Hom_R(M^∨, Γ(W, O(n)))`, canonically
`Γ(W, O(n)) ⊗_R M` because `M` is finite projective; no basis of `M` is used anywhere.  On the
standard charts:

* `coeffSec₀ : Γ(U₀, O(n) ⊗ M) ≃+ R[x] ⊗_R M`, `coeffSec₁ : Γ(U₁, O(n) ⊗ M) ≃+ R[y] ⊗_R M`,
  `coeffSec₀₁ : Γ(U₀ ∩ U₁, O(n) ⊗ M) ≃+ R[x,x⁻¹] ⊗_R M`;
* **the actual restriction differential** (`P1TwistCoeff_cechD`) is `(f, g) ↦ x^n g(x⁻¹) - f`
  tensored with `M`.

Main results (all about Mathlib's derived-functor cohomology `Sheaf.H'` of the actual sheaf):

* **(C1)** `P1TwistCoeff_self_iso : P1TwistCoeff R n R ≅ P1Twist R n`;
* **(C2)** `P1TwistCoeff_sheafH_equiv : H^j(ℙ¹_R, O(n) ⊗ M) ≃+ H^j(ℙ¹_R, O(n)) ⊗_R M` for every
  `j` (in particular `j = 0, 1`), and `P1TwistCoeff_sheafH2_eq_zero`;
* affine vanishing `H¹ = H² = 0` on `U₀`, `U₁` and `H¹ = 0` on `U₀ ∩ U₁` for the coefficient sheaf,
  and the Mayer–Vietoris presentation `H¹(ℙ¹, O(n) ⊗ M) ≃+ coker(d)` (`P1TwistCoeff_sheafH1_cech`);
* finite free coefficients: `H^j(O(n) ⊗ R^r) ≃+ H^j(O(n))^r` (`P1TwistCoeff_free_sheafH_equiv`).

The proof of (C2) is the formal comparison `H^q(W, Hom_R(N, A)) ≃ Hom_R(N, H^q(W, A))` for `N`
finite projective (`coeffH'Hom_bijective`), followed by `Hom_R(M^∨, H) ≃ H ⊗_R M`.  No flat base
change theorem is assumed.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace TensorProduct
  ArithCoh.Geom ArithCoh.SheafCoh

namespace ArithCoh.P1Geom

variable (R : Type u) [CommRing R]

/-- `R` acts on `O(n)` by multiplication with constant functions. -/
def p1TwistAction (n : ℤ) : ModulesRAction R (P1Twist R n) where
  act := scalMul R n
  act_one := scalMul_one n
  act_mul := scalMul_mul n
  act_add := scalMul_add n

lemma p1TwistAction_toAb_act (n : ℤ) (r : R) : (p1TwistAction R n).toAb.act r = scalAb R n r :=
  rfl

variable (M : Type u) [AddCommGroup M] [Module R M]

/-- **The coefficient sheaf `O(n) ⊗_R M`** on `ℙ¹_R`, realised as the actual sheaf of `𝒪`-modules
`Hom_R(M^∨, O(n))`. -/
def P1TwistCoeff (n : ℤ) : (P1Proj R).Modules :=
  coeffModule (p1TwistAction R n) (Module.Dual R M)

/-- The abelian sheaf underlying `P1TwistCoeff R n M`. -/
abbrev twistCoeffAb (n : ℤ) : Sheaf (Opens.grothendieckTopology (P1Proj R)) AddCommGrpCat.{u} :=
  (SheafOfModules.toSheaf (P1Proj R).ringCatSheaf).obj (P1TwistCoeff R M n)

lemma twistCoeffAb_eq (n : ℤ) :
    twistCoeffAb R M n = coeffSheaf (p1TwistAction R n).toAb (Module.Dual R M) := rfl

/-! ### (C1) -/

/-- **(C1)** `P1TwistCoeff R n R ≅ P1Twist R n`, as sheaves of `𝒪`-modules. -/
def P1TwistCoeff_self_iso (n : ℤ) : P1TwistCoeff R R n ≅ P1Twist R n :=
  coeffModuleDualSelfIso (p1TwistAction R n)

/-! ### Standard-chart sections -/

section Sections

variable {R M}

/-- Transport of sections of `Hom_R(N, A)` along an `R`-linear identification of sections of `A`. -/
def coeffSubEquiv {X : TopCat.{u}} {A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (ρ : SheafRAction R A) (N : Type u) [AddCommGroup N] [Module R N] {W : Opens X}
    {P : Type u} [AddCommGroup P] [Module R P] (e : A.val.obj (op W) ≃+ P)
    (he : ∀ r x, e (ρ.smul W r x) = r • e x) : coeffSub ρ N W ≃+ (N →ₗ[R] P) where
  toFun φ :=
    { toFun := fun ν => e (φ.1 ν)
      map_add' := fun ν μ => by rw [map_add, map_add]
      map_smul' := fun r ν => by rw [coeffSub_smul, he]; rfl }
  invFun ψ := ⟨{ toFun := fun ν => e.symm (ψ ν)
                 map_zero' := by rw [map_zero, map_zero]
                 map_add' := fun ν μ => by rw [map_add, map_add] },
    fun r ν => by
      apply e.injective
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_smul, AddEquiv.apply_symm_apply, he]⟩
  left_inv φ := Subtype.ext (AddMonoidHom.ext fun ν => e.symm_apply_apply _)
  right_inv ψ := LinearMap.ext fun ν => e.apply_symm_apply _
  map_add' φ ψ := LinearMap.ext fun ν => map_add e _ _

lemma coeffSubEquiv_apply {X : TopCat.{u}} {A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (ρ : SheafRAction R A) (N : Type u) [AddCommGroup N] [Module R N] {W : Opens X}
    {P : Type u} [AddCommGroup P] [Module R P] (e : A.val.obj (op W) ≃+ P)
    (he : ∀ r x, e (ρ.smul W r x) = r • e x) (φ : coeffSub ρ N W) (ν : N) :
    coeffSubEquiv ρ N e he φ ν = e (φ.1 ν) := rfl

variable (n : ℤ)

lemma twistSec₀_smul (r : R) (x : Γ(P1Twist R n, U₀ R)) :
    twistSec₀ R n ((p1TwistAction R n).toAb.smul (U₀ R) r x) = r • twistSec₀ R n x := by
  rw [Polynomial.smul_eq_C_mul]; exact twistSec₀_scalMul n r x

lemma twistSec₁_smul (r : R) (x : Γ(P1Twist R n, U₁ R)) :
    twistSec₁ R n ((p1TwistAction R n).toAb.smul (U₁ R) r x) = r • twistSec₁ R n x := by
  rw [Polynomial.smul_eq_C_mul]; exact twistSec₁_scalMul n r x

lemma twistSec₀₁_smul (r : R) (x : Γ(P1Twist R n, U₀ R ⊓ U₁ R)) :
    twistSec₀₁ R n ((p1TwistAction R n).toAb.smul (U₀ R ⊓ U₁ R) r x) = r • twistSec₀₁ R n x := by
  rw [Algebra.smul_def]; exact twistSec₀₁_scalMul n r x

variable [Module.Finite R M] [Module.Projective R M]

/-- `Γ(U₀, O(n) ⊗ M) ≃+ R[x] ⊗_R M`. -/
def coeffSec₀ : Γ(P1TwistCoeff R M n, U₀ R) ≃+ Polynomial R ⊗[R] M :=
  (coeffSubEquiv (p1TwistAction R n).toAb (Module.Dual R M) (twistSec₀ R n)
    (twistSec₀_smul n)).trans (homDualTensorEquiv R M (Polynomial R)).symm.toAddEquiv

/-- `Γ(U₁, O(n) ⊗ M) ≃+ R[y] ⊗_R M`. -/
def coeffSec₁ : Γ(P1TwistCoeff R M n, U₁ R) ≃+ Polynomial R ⊗[R] M :=
  (coeffSubEquiv (p1TwistAction R n).toAb (Module.Dual R M) (twistSec₁ R n)
    (twistSec₁_smul n)).trans (homDualTensorEquiv R M (Polynomial R)).symm.toAddEquiv

/-- `Γ(U₀ ∩ U₁, O(n) ⊗ M) ≃+ R[x,x⁻¹] ⊗_R M`. -/
def coeffSec₀₁ : Γ(P1TwistCoeff R M n, U₀ R ⊓ U₁ R) ≃+ LaurentPolynomial R ⊗[R] M :=
  (coeffSubEquiv (p1TwistAction R n).toAb (Module.Dual R M) (twistSec₀₁ R n)
    (twistSec₀₁_smul n)).trans (homDualTensorEquiv R M (LaurentPolynomial R)).symm.toAddEquiv

/-- `x ↦ x` from `R[x]` to `R[x,x⁻¹]`. -/
abbrev laurentRes₀ : Polynomial R →ₗ[R] LaurentPolynomial R := Polynomial.toLaurentAlg.toLinearMap

/-- `g(y) ↦ x^n g(x⁻¹)` from `R[y]` to `R[x,x⁻¹]`. -/
abbrev laurentRes₁ : Polynomial R →ₗ[R] LaurentPolynomial R :=
  LinearMap.mulLeft R (LaurentPolynomial.T n : LaurentPolynomial R) ∘ₗ
    (LaurentPolynomial.invert (R := R)).toLinearMap ∘ₗ Polynomial.toLaurentAlg.toLinearMap

omit [Module.Finite R M] [Module.Projective R M] in
lemma tensorToHomDual_rTensor {P P' : Type*} [AddCommGroup P] [Module R P] [AddCommGroup P']
    [Module R P'] (L : P →ₗ[R] P') (t : P ⊗[R] M) :
    tensorToHomDual R M P' (L.rTensor M t) = L ∘ₗ tensorToHomDual R M P t := by
  induction t using TensorProduct.induction_on with
  | zero => ext; simp
  | tmul p m => ext φ; simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, LinearMap.comp_add]

/-- **The actual restriction differential of `O(n) ⊗ M`** for the standard cover is
`(f, g) ↦ x^n g(x⁻¹) - f`, tensored with `M`: for sections `a` over `U₀` and `b` over `U₁`, the
Čech differential `b|_{U₀∩U₁} - a|_{U₀∩U₁}` has coordinates
`(laurentRes₁ ⊗ id_M)(coeffSec₁ b) - (laurentRes₀ ⊗ id_M)(coeffSec₀ a)`. -/
theorem P1TwistCoeff_cechD (a : Γ(P1TwistCoeff R M n, U₀ R)) (b : Γ(P1TwistCoeff R M n, U₁ R)) :
    coeffSec₀₁ n (twoOpenD (X := (P1Proj R).toTopCat) (twistCoeffAb R M n) (U₀ R) (U₁ R) (a, b)) =
      (laurentRes₁ n).rTensor M (coeffSec₁ n b) - laurentRes₀.rTensor M (coeffSec₀ n a) := by
  apply (homDualTensorEquiv R M (LaurentPolynomial R)).injective
  rw [map_sub]
  change tensorToHomDual R M _ ((homDualTensorEquiv R M _).symm _) =
    tensorToHomDual R M _ ((laurentRes₁ n).rTensor M ((homDualTensorEquiv R M _).symm _)) -
    tensorToHomDual R M _ (laurentRes₀.rTensor M ((homDualTensorEquiv R M _).symm _))
  rw [tensorToHomDual_rTensor, tensorToHomDual_rTensor]
  change (homDualTensorEquiv R M _) ((homDualTensorEquiv R M _).symm _) =
    _ ∘ₗ (homDualTensorEquiv R M _) ((homDualTensorEquiv R M _).symm _) -
    _ ∘ₗ (homDualTensorEquiv R M _) ((homDualTensorEquiv R M _).symm _)
  simp only [LinearEquiv.apply_symm_apply]
  refine LinearMap.ext fun ν => ?_
  have := geometricCechD_eq_ringCechD R n (a.1 ν) (b.1 ν)
  rw [P1Cech.ringCechD_apply] at this
  exact this

end Sections

/-! ### Affine vanishing and Mayer–Vietoris for the coefficient sheaf -/

section Cohomology

variable [Module.Finite R M] [Module.Projective R M]

theorem P1TwistCoeff_H1_U₀_eq_zero (n : ℤ) : Subsingleton ((twistCoeffAb R M n).H' 1 (U₀ R)) :=
  coeffSheaf_H'_subsingleton (X := (P1Proj R).toTopCat) (p1TwistAction R n).toAb (Module.Dual R M) 1 _ (P1Twist_H1_U₀_eq_zero R n)

theorem P1TwistCoeff_H1_U₁_eq_zero (n : ℤ) : Subsingleton ((twistCoeffAb R M n).H' 1 (U₁ R)) :=
  coeffSheaf_H'_subsingleton (X := (P1Proj R).toTopCat) (p1TwistAction R n).toAb (Module.Dual R M) 1 _ (P1Twist_H1_U₁_eq_zero R n)

theorem P1TwistCoeff_H1_U₀₁_eq_zero (n : ℤ) :
    Subsingleton ((twistCoeffAb R M n).H' 1 (U₀ R ⊓ U₁ R)) :=
  coeffSheaf_H'_subsingleton (X := (P1Proj R).toTopCat) (p1TwistAction R n).toAb (Module.Dual R M) 1 _ (P1Twist_H1_U₀₁_eq_zero R n)

theorem P1TwistCoeff_H2_U₀_eq_zero (n : ℤ) : Subsingleton ((twistCoeffAb R M n).H' 2 (U₀ R)) :=
  coeffSheaf_H'_subsingleton (X := (P1Proj R).toTopCat) (p1TwistAction R n).toAb (Module.Dual R M) 2 _ (P1Twist_H2_U₀_eq_zero R n)

theorem P1TwistCoeff_H2_U₁_eq_zero (n : ℤ) : Subsingleton ((twistCoeffAb R M n).H' 2 (U₁ R)) :=
  coeffSheaf_H'_subsingleton (X := (P1Proj R).toTopCat) (p1TwistAction R n).toAb (Module.Dual R M) 2 _ (P1Twist_H2_U₁_eq_zero R n)

/-- **`H²(ℙ¹_R, O(n) ⊗ M) = 0`.** -/
theorem P1TwistCoeff_sheafH2_eq_zero (n : ℤ) : Subsingleton ((twistCoeffAb R M n).H' 2 ⊤) :=
  coeffSheaf_H'_subsingleton (X := (P1Proj R).toTopCat) (p1TwistAction R n).toAb (Module.Dual R M) 2 _ (P1Twist_sheafH2_eq_zero R n)

/-- **Mayer–Vietoris for the coefficient sheaf, degree 0**: `H⁰(ℙ¹, O(n) ⊗ M) ≃+ ker d`. -/
def P1TwistCoeff_sheafH0_cech (n : ℤ) :
    (twistCoeffAb R M n).H' 0 ⊤ ≃+
      (twoOpenD (X := (P1Proj R).toTopCat) (twistCoeffAb R M n) (U₀ R) (U₁ R)).ker :=
  (H'congr R (twistCoeffAb R M n) 0 (P1_cover R).symm).trans
    (H0_union_equiv (X := (P1Proj R).toTopCat) (twistCoeffAb R M n) (U₀ R) (U₁ R))

set_option synthInstance.maxHeartbeats 200000 in
/-- **Mayer–Vietoris for the coefficient sheaf, degree 1**: `H¹(ℙ¹, O(n) ⊗ M) ≃+ coker d`, using
the affine vanishing of `H¹(U_i, O(n) ⊗ M)`. -/
def P1TwistCoeff_sheafH1_cech (n : ℤ) :
    (twistCoeffAb R M n).H' 1 ⊤ ≃+
      ((twistCoeffAb R M n).val.obj (op (U₀ R ⊓ U₁ R)) ⧸
        (twoOpenD (X := (P1Proj R).toTopCat) (twistCoeffAb R M n) (U₀ R) (U₁ R)).range) :=
  (H'congr R (twistCoeffAb R M n) 1 (P1_cover R).symm).trans
    (H1_union_equiv (X := (P1Proj R).toTopCat) (twistCoeffAb R M n) (U₀ R) (U₁ R)
      (P1TwistCoeff_H1_U₀_eq_zero R M n) (P1TwistCoeff_H1_U₁_eq_zero R M n))

/-! ### (C2) -/

/-- `Hom_R`-maps `N → H^j(W, O(n))` (with the geometric `R`-module structure). -/
def homRHEquiv (N : Type u) [AddCommGroup N] [Module R N] (n : ℤ) (j : ℕ)
    (W : (P1Proj R).Opens) :
    homRH (p1TwistAction R n).toAb N j W ≃+ (N →ₗ[R] (twistAb R n).H' j W) where
  toFun ψ := { toFun := ψ.1, map_add' := map_add ψ.1, map_smul' := fun r ν => ψ.2 r ν }
  invFun ψ := ⟨ψ.toAddMonoidHom, fun r ν => ψ.map_smul r ν⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **(C2)** For a finite projective `R`-module `M` and every degree `j`,

  `H^j(ℙ¹_R, O(n) ⊗ M) ≃+ H^j(ℙ¹_R, O(n)) ⊗_R M`,

where the left side is Mathlib's derived-functor cohomology of the actual coefficient sheaf
`P1TwistCoeff R n M`. -/
def P1TwistCoeff_sheafH_equiv (n : ℤ) (j : ℕ) :
    (twistCoeffAb R M n).H' j ⊤ ≃+ (twistAb R n).H' j ⊤ ⊗[R] M :=
  ((coeffH'Equiv (p1TwistAction R n).toAb (Module.Dual R M) j ⊤).trans
    (homRHEquiv R (Module.Dual R M) n j ⊤)).trans
    (homDualTensorEquiv R M ((twistAb R n).H' j ⊤)).symm.toAddEquiv

/-- The comparison (C2) on classes: `x ↦ ∑`-free description, `(C2 x)` corresponds under
`H ⊗ M ≃ Hom_R(M^∨, H)` to `ψ ↦ (ev_ψ)_* x`. -/
lemma P1TwistCoeff_sheafH_equiv_spec (n : ℤ) (j : ℕ) (x : (twistCoeffAb R M n).H' j ⊤)
    (ψ : Module.Dual R M) :
    tensorToHomDual R M _ (P1TwistCoeff_sheafH_equiv R M n j x) ψ =
      H'map (evalHom (p1TwistAction R n).toAb (Module.Dual R M) ψ) j ⊤ x := by
  change (homDualTensorEquiv R M _) ((homDualTensorEquiv R M _).symm _) ψ = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The sheaf morphism `O(n) → O(n) ⊗ M`, `s ↦ s ⊗ m` (in the model: `s ↦ (ψ ↦ ψ(m) s)`). -/
def tensorWith (n : ℤ) (m : M) : P1Twist R n ⟶ P1TwistCoeff R M n :=
  coordModuleHom (p1TwistAction R n) (Module.Dual R M) (Module.Dual.eval R M m)

/-- **(C2) sends `(· ⊗ m)_* η` to `η ⊗ m`.** The pure tensor `η ⊗ m` is realised by an actual
cohomology class of the coefficient sheaf: the image of `η` under the sheaf map `s ↦ s ⊗ m`. -/
theorem P1TwistCoeff_sheafH_equiv_tensorWith (n : ℤ) (j : ℕ) (m : M)
    (η : (twistAb R n).H' j ⊤) :
    P1TwistCoeff_sheafH_equiv R M n j
      (H'map ((SheafOfModules.toSheaf _).map (tensorWith R M n m)) j ⊤ η) = η ⊗ₜ m := by
  apply (homDualTensorEquiv R M _).injective
  ext ψ
  change tensorToHomDual R M _ _ ψ = tensorToHomDual R M _ _ ψ
  rw [P1TwistCoeff_sheafH_equiv_spec, tensorToHomDual_tmul]
  refine (H'map_comp (coordHom (p1TwistAction R n).toAb (Module.Dual R M)
    (Module.Dual.eval R M m)) (evalHom _ _ ψ) j ⊤ η).symm.trans ?_
  rw [coordHom_comp_evalHom]
  rfl

/-- Finite free coefficients: `H^j(O(n) ⊗ R^r) ≃+ H^j(O(n))^r`. -/
def P1TwistCoeff_free_sheafH_equiv (r : ℕ) (n : ℤ) (j : ℕ) :
    (twistCoeffAb R (Fin r → R) n).H' j ⊤ ≃+ (Fin r → (twistAb R n).H' j ⊤) :=
  (P1TwistCoeff_sheafH_equiv R (Fin r → R) n j).trans
    (TensorProduct.piScalarRight R R ((twistAb R n).H' j ⊤) (Fin r)).toAddEquiv

end Cohomology

end ArithCoh.P1Geom
