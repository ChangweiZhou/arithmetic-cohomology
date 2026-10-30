import RequestProject.Deligne.VecBundleFilt3

/-!
# Associativity of (11.1.3): the model-level tools (§9 inputs, F1d)

* `ModelFilt3.cmp_σ23_σ13`: the readings `σ23`, `σ13` of the model of `E₃` in a `ModelFilt3`
  differ only in the bookkeeping of ranks; `cmp` between them is `castCx.symm`
  (`modelIso_self_castExt`).
* **`ModelFilt3.assoc_equiv`**: `ModelFilt3.assoc_tmul` as an equality of equivalences
  `σ23.lam ≃ m1.lam ⊗ (n2.lam ⊗ n3.lam)`.
* `toLam E m : m.lam ≃ E.lam`, `ofLam E m : E.lam ≃ m.lam` (`cmp` typed into `E.lam`), `cmp_refl`,
  `toLam_ofLam`.
* **`SES.lamAdd_eq_any`**: `SE.lamAdd = ofLam σ ≫ σ.add ≫ (toLam m' ⊗ toLam m'')` for a model `σ`
  over **any** models `m'`, `m''` (from `SES.Model.add_indep`); **`SES.cmp_lamAdd`**.
* `congr_congr_lin`, `congr_assoc_lin`: the linear cases of `TensorProduct.congr_congr` and
  `TensorProduct.map_map_assoc` (explicit instantiation keeps elaboration cheap on `detCx` types).

General: any nontrivial commutative ring, any ranks.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.RR.RRBunModel

variable {R : Type u} [CommRing R] [Nontrivial R] {E1 E2 E3 L2 L3 F : RRBunModel R}
  {S12 : SES E1 E2 L2} {S23 : SES E2 E3 L3} {S13 : SES E1 E3 F} {SF : SES L2 F L3}
  {m1 : E1.Model} {n2 : L2.Model} {n3 : L3.Model}

omit [Nontrivial R] in
lemma castExt_arrowCongr_rfl {P0 P1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1]
    [Module R P1] {p0 p1 : ℕ} (x : detCx (R := R) P0 P1 p0 p1) :
    LinearEquiv.arrowCongr (castExt (rfl : p1 = p1)) (castExt (rfl : p0 = p0)) x = x := rfl

/-- `modelIso` from a model to itself with relabelled ranks is the cast of exterior powers. -/
lemma modelIso_self_castExt {P0 P1 C0 C1 : Type u} [AddCommGroup P0] [Module R P0]
    [AddCommGroup P1] [Module R P1] [AddCommGroup C0] [Module R C0] [AddCommGroup C1]
    [Module R C1] [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1]
    [Module.Projective R P1] {d : P0 →ₗ[R] P1} {dC : C0 →ₗ[R] C1} {u0 : P0 →ₗ[R] C0}
    {u1 : P1 →ₗ[R] C1} (hu : IsQIso d dC u0 u1) {p0 p1 q0 q1 : ℕ}
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1)
    (hQ0 : HasRank (R := R) P0 q0) (hQ1 : HasRank (R := R) P1 q1) (e0 : p0 = q0) (e1 : p1 = q1)
    (x : detCx (R := R) P0 P1 p0 p1) :
    modelIso hu hu hP0 hP1 hQ0 hQ1 x = LinearEquiv.arrowCongr (castExt e1) (castExt e0) x := by
  subst e0 e1
  rw [modelIso_self, castExt_arrowCongr_rfl]

/-- `cmp` between the two readings `σ23`, `σ13` of the model of `E₃` is `castCx.symm`. -/
theorem ModelFilt3.cmp_σ23_σ13 (X : ModelFilt3 S12 S23 S13 SF m1 n2 n3) :
    (E3.cmp X.σ23.toModel X.σ13.toModel : X.σ23.toModel.lam ≃ₗ[R] X.σ13.toModel.lam) =
      (castCx (D0 := X.P0) (D1 := X.P1) m1.p0 m1.p1 n2.p0 n2.p1 n3.p0 n3.p1).symm :=
  LinearEquiv.ext fun ψ => (modelIso_self_castExt X.model X.σ23.hP0 X.σ23.hP1 X.σ13.toModel.hP0
    X.σ13.toModel.hP1 (Nat.add_assoc m1.p0 n2.p0 n3.p0) (Nat.add_assoc m1.p1 n2.p1 n3.p1) ψ).trans
    rfl

omit [Nontrivial R] in
lemma trans_eq_of_comp_symm {M N P : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] [AddCommMonoid P] [Module R P] (A : M ≃ₗ[R] N) (T : N ≃ₗ[R] P) (C : M ≃ₗ[R] P)
    (h : C.toLinearMap ∘ₗ A.symm.toLinearMap = T.toLinearMap) : A.trans T = C :=
  LinearEquiv.ext fun ψ => by
    have e := LinearMap.congr_fun h (A ψ)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at e
    rw [LinearEquiv.trans_apply, ← e]

/-- `assoc_tmul` as an equality of equivalences on the models. -/
theorem ModelFilt3.assoc_equiv (X : ModelFilt3 S12 S23 S13 SF m1 n2 n3) :
    ((X.σ23.add.trans (TensorProduct.congr X.σ12.add (LinearEquiv.refl R n3.lam))).trans
        (TensorProduct.assoc R m1.lam n2.lam n3.lam) :
        X.σ23.toModel.lam ≃ₗ[R] m1.lam ⊗[R] (n2.lam ⊗[R] n3.lam)) =
      ((castCx (D0 := X.P0) (D1 := X.P1) m1.p0 m1.p1 n2.p0 n2.p1 n3.p0 n3.p1).symm.trans
        X.σ13.add).trans (TensorProduct.congr (LinearEquiv.refl R m1.lam) X.σF.add) := by
  apply trans_eq_of_comp_symm
  refine TensorProduct.ext_threefold fun a c e => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, TensorProduct.congr_symm_tmul, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, TensorProduct.assoc_tmul]
  rw [X.assoc_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.apply_symm_apply]

omit [Nontrivial R] in
lemma congr_congr_lin {M N P Q M3 N3 : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] [AddCommMonoid M3]
    [Module R M3] [AddCommMonoid N3] [Module R N3] (f2 : P ≃ₗ[R] M3) (g2 : Q ≃ₗ[R] N3)
    (f1 : M ≃ₗ[R] P) (g1 : N ≃ₗ[R] Q) (x : M ⊗[R] N) :
    TensorProduct.congr f2 g2 (TensorProduct.congr f1 g1 x) =
      TensorProduct.congr (f1.trans f2) (g1.trans g2) x :=
  TensorProduct.congr_congr f2 g2 f1 g1 x

omit [Nontrivial R] in
lemma congr_assoc_lin {M N P M' N' P' : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] [AddCommMonoid P] [Module R P] [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] [AddCommMonoid P'] [Module R P'] (f : M ≃ₗ[R] M')
    (g : N ≃ₗ[R] N') (h : P ≃ₗ[R] P') (x : (M ⊗[R] N) ⊗[R] P) :
    TensorProduct.congr f (TensorProduct.congr g h) (TensorProduct.assoc R M N P x) =
      TensorProduct.assoc R M' N' P' (TensorProduct.congr (TensorProduct.congr f g) h x) :=
  TensorProduct.map_map_assoc f.toLinearMap g.toLinearMap h.toLinearMap x

/-- `λ` on a model, identified with `λ` on the given model (typed into `E.lam`). -/
def toLam (E : RRBunModel R) (m : E.Model) : m.lam ≃ₗ[R] E.lam := E.cmp m E.self

/-- `λ` on the given model, identified with `λ` on a model `m`. -/
def ofLam (E : RRBunModel R) (m : E.Model) : E.lam ≃ₗ[R] m.lam := E.cmp E.self m

/-- `cmp` from a model to itself is the identity, as an equivalence. -/
lemma cmp_refl (E : RRBunModel R) (m : E.Model) :
    (E.cmp m m : m.lam ≃ₗ[R] m.lam) = LinearEquiv.refl R m.lam :=
  LinearEquiv.ext fun φ => E.cmp_self m φ

lemma toLam_ofLam (E : RRBunModel R) (m m' : E.Model) :
    ((E.toLam m).trans (E.ofLam m') : m.lam ≃ₗ[R] m'.lam) = E.cmp m m' :=
  LinearEquiv.ext fun φ => E.cmp_trans m E.self m' φ

/-- **`lamAdd` on any model** `σ` of the sequence (over any models `m'`, `m''`): `SES.lamAdd_eq`
followed by `add_indep`. -/
theorem SES.lamAdd_eq_any {E' E E'' : RRBunModel R} (SE : SES E' E E'') {m' : E'.Model}
    {m'' : E''.Model} (σ : SE.Model m' m'') :
    (SE.lamAdd : E.lam ≃ₗ[R] E'.lam ⊗[R] E''.lam) =
      ((E.ofLam σ.toModel).trans σ.add).trans
        (TensorProduct.congr (E'.toLam m') (E''.toLam m'')) := by
  refine LinearEquiv.ext fun φ => ?_
  change SE.lamAdd φ = TensorProduct.map (E'.cmp m' E'.self).toLinearMap
    (E''.cmp m'' E''.self).toLinearMap (σ.add (E.cmp E.self σ.toModel φ))
  rw [SES.Model.add_indep σ (SE.exists_model E'.self E''.self).some, cmp_trans]
  rfl

/-- On a model over the given models, `cmp` followed by `lamAdd` is the model's `add`. -/
theorem SES.cmp_lamAdd {E' E E'' : RRBunModel R} (SE : SES E' E E'')
    (σ : SE.Model E'.self E''.self) :
    ((E.toLam σ.toModel).trans SE.lamAdd : σ.toModel.lam ≃ₗ[R] E'.lam ⊗[R] E''.lam) =
      σ.add.trans (TensorProduct.congr (E'.toLam E'.self) (E''.toLam E''.self)) := by
  rw [SES.lamAdd_eq_any SE σ, ← LinearEquiv.trans_assoc, ← LinearEquiv.trans_assoc,
    toLam_ofLam, cmp_refl, LinearEquiv.refl_trans]

end ArithCoh.Deligne.RR.RRBunModel
