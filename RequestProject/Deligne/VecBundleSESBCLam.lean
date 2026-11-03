import RequestProject.Deligne.VecBundleSESBC

/-!
# Base change of the additivity isomorphism of bundles (§9 inputs, F2b)

* `cmp_symm`: `(E.cmp m m').symm = E.cmp m' m`.
* **`SES.lamAdd_symm_tmul`**: `SE.lamAdd.symm (φ' ⊗ φ'') = cmp σ E.self (σ.add.symm (φ' ⊗ φ''))`
  for **any** model `σ` of `SE` over the given models.
* **`SES.lamAdd_baseChange`**: for flat charts of `E''` and one model `σ` of `SE` whose base
  change stays a quasi-isomorphism,
  `lamBC (SE.lamAdd.symm (φ' ⊗ φ'')) = (SE.baseChange S …).lamAdd.symm (lamBC φ' ⊗ lamBC φ'')`.
  From `SES.Model.add_baseChange`, `cmp_baseChange`, `SES.lamAdd_eq_any` (hence `add_indep`).
* **`SES.lamAdd_baseChange_flat`**: the same when `E(U₀₁)` is also flat (every model of `E`
  is universal, `IsQIso.baseChange_of_flat`).

General: any nontrivial commutative rings `R → S`, any ranks.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.RR.RRBunModel

variable {R : Type u} [CommRing R] [Nontrivial R] {E' E E'' : RRBunModel R}

/-- `cmp` reversed is the inverse. -/
lemma cmp_symm (F : RRBunModel R) (m m' : F.Model) :
    ((F.cmp m m').symm : m'.lam ≃ₗ[R] m.lam) = F.cmp m' m :=
  LinearEquiv.ext fun φ => by
    rw [LinearEquiv.symm_apply_eq, cmp_trans, cmp_self]

/-- **`lamAdd.symm` on any model** `σ` over the given models. -/
theorem SES.lamAdd_symm_tmul (SE : SES E' E E'') (σ : SE.Model E'.self E''.self)
    (φ' : E'.lam) (φ'' : E''.lam) :
    SE.lamAdd.symm (φ' ⊗ₜ φ'') = E.cmp σ.toModel E.self (σ.add.symm (φ' ⊗ₜ φ'')) := by
  rw [LinearEquiv.symm_apply_eq]
  have h := LinearEquiv.congr_fun (SES.lamAdd_eq_any SE σ)
    (E.cmp σ.toModel E.self (σ.add.symm (φ' ⊗ₜ φ'')))
  refine Eq.trans ?_ h.symm
  change φ' ⊗ₜ φ'' = TensorProduct.congr (E'.cmp E'.self E'.self) (E''.cmp E''.self E''.self)
    (σ.add (E.cmp E.self σ.toModel (E.cmp σ.toModel E.self (σ.add.symm (φ' ⊗ₜ φ'')))))
  rw [cmp_trans, cmp_self, LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul, cmp_self,
    cmp_self]

variable (S : Type u) [CommRing S] [Algebra R S] [Nontrivial S]
  [Module.Flat R E''.E0] [Module.Flat R E''.E1] [Module.Flat R E''.E01]

/-- **`lamAdd` commutes with base change**, given one model `σ` of the sequence over the given
models whose base change stays a quasi-isomorphism. -/
theorem SES.lamAdd_baseChange (SE : SES E' E E'') (hS' : E'.self.BCQ S) (hS : E.self.BCQ S)
    (hS'' : E''.self.BCQ S) (σ : SE.Model E'.self E''.self) (hσ : σ.toModel.BCQ S)
    (φ' : E'.lam) (φ'' : E''.lam) :
    E.lamBC S hS (SE.lamAdd.symm (φ' ⊗ₜ φ'')) =
      (SE.baseChange S hS' hS hS'').lamAdd.symm (E'.lamBC S hS' φ' ⊗ₜ E''.lamBC S hS'' φ'') := by
  have l1 := congrArg (E.lamBC S hS) (SES.lamAdd_symm_tmul SE σ φ' φ'')
  have r1 := SES.lamAdd_symm_tmul (SE.baseChange S hS' hS hS'') (SES.Model.bc S σ hS' hS'' hσ)
    (E'.lamBC S hS' φ') (E''.lamBC S hS'' φ'')
  refine l1.trans (Eq.trans ?_ r1.symm)
  exact (cmp_baseChange S E hS σ.toModel E.self hσ hS _).trans
    (congrArg _ (SES.Model.add_baseChange S σ φ' φ''))

/-- **`lamAdd` commutes with base change** for flat `E(U₀₁)` and flat charts of `E''`. -/
theorem SES.lamAdd_baseChange_flat [Module.Flat R E.E01] (SE : SES E' E E'')
    (hS' : E'.self.BCQ S) (hS : E.self.BCQ S) (hS'' : E''.self.BCQ S) (φ' : E'.lam)
    (φ'' : E''.lam) :
    E.lamBC S hS (SE.lamAdd.symm (φ' ⊗ₜ φ'')) =
      (SE.baseChange S hS' hS hS'').lamAdd.symm (E'.lamBC S hS' φ' ⊗ₜ E''.lamBC S hS'' φ'') :=
  SE.lamAdd_baseChange S hS' hS hS'' (SE.exists_model E'.self E''.self).some
    ((SE.exists_model E'.self E''.self).some.model.baseChange_of_flat S) φ' φ''

end ArithCoh.Deligne.RR.RRBunModel
