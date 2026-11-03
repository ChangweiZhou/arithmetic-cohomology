import RequestProject.Deligne.VecBundleIc2
import RequestProject.Deligne.VecBundleAddIndep

/-!
# Additivity of `I c²` for short exact sequences of bundles (Deligne (9.7.9)) (§9 inputs, B5c)

For `SE : 0 → E' → E → E'' → 0` (`RRBunModel.SES`) and line bundles `O`, `D'`, `D''`, `D`
(`det E'`, `det E''`, `det E = det E' ⊗ det E''`; the identification of `D` with
`det E` and with `D' ⊗ D''` is the caller's datum, as in `RRChart`):

  **`SES.ic2Add`** : `I c²(E) ≃ (I c²(E') ⊗ I c²(E'')) ⊗ ⟨D', D''⟩`,

`⟨D', D''⟩ = Hom(λD' ⊗ λD'', λD ⊗ λO)` (D3b-1's `pairDet` for `CBun`s; for `B.toVBun` the
lines are the same by `rfl`), with `I c²(E)` in rank `rk E' + rk E''`. It is
`ic2Add (SE.lamAdd)`: the Koszul sign of `λE ≃ λE' ⊗ λE''` is `detSESK`'s.

**`SES.ic2Add_indep`** (model independence and naturality): computing every `λ` on other
models — any model `σ` of the sequence, over any models of `E'`, `E''`, and any models of
`D`, `D'`, `D''` — the corresponding `ic2Add σ.add` agrees with `SE.ic2Add` through A's
`ic2Map` of the comparison isomorphisms.

General: any nontrivial commutative ring, any ranks.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.RR.RRBunModel

variable {R : Type u} [CommRing R] [Nontrivial R] {E' E E'' : RRBunModel R}

/-- `σ.add` on the bundles `E.withModel σ.toModel`, `E'.withModel m'`, `E''.withModel m''`. -/
def SES.Model.addW {SE : SES E' E E''} {m' : E'.Model} {m'' : E''.Model} (σ : SE.Model m' m'') :
    (E.withModel σ.toModel).lam ≃ₗ[R] (E'.withModel m').lam ⊗[R] (E''.withModel m'').lam :=
  σ.add

/-- `λE ≃ λE' ⊗ λE''` on `σ`, transported to `σ` through the canonical comparisons. -/
theorem SES.lamAdd_remodel (SE : SES E' E E'') {m' : E'.Model} {m'' : E''.Model}
    (σ : SE.Model m' m'') :
    (E.remodel σ.toModel).trans σ.addW =
      SE.lamAdd.trans (TensorProduct.congr (E'.remodel m') (E''.remodel m'')) := by
  refine LinearEquiv.ext fun φ => ?_
  have h := SES.Model.add_indep (SE.exists_model E'.self E''.self).some σ
    (E.cmp E.self (SE.exists_model E'.self E''.self).some.toModel φ)
  rw [cmp_trans] at h
  exact h.symm

/-- **Additivity of `I c²` (Deligne (9.7.9))** for a short exact sequence of bundles:
`I c²(E) ≃ (I c²(E') ⊗ I c²(E'')) ⊗ ⟨D', D''⟩`. -/
def SES.ic2Add (SE : SES E' E E'') (O D D' D'' : RRBunModel R) :
    ic2 R E.lam O.lam D.lam (E'.rk + E''.rk) ≃ₗ[R]
      (ic2 R E'.lam O.lam D'.lam E'.rk ⊗[R] ic2 R E''.lam O.lam D''.lam E''.rk) ⊗[R]
        pairLine R O.lam D.lam D'.lam D''.lam :=
  RR.ic2Add SE.lamAdd

/-- **`I c²` additivity is independent of all models.** -/
theorem SES.ic2Add_indep (SE : SES E' E E'') (O D D' D'' : RRBunModel R) {m' : E'.Model}
    {m'' : E''.Model} (σ : SE.Model m' m'') (μ : D.Model) (μ' : D'.Model) (μ'' : D''.Model) :
    (ic2Map (E'.rk + E''.rk) (E.remodel σ.toModel) (D.remodel μ)).trans
        (RR.ic2Add (LO := O.lam) (LD := (D.withModel μ).lam) (LD' := (D'.withModel μ').lam)
          (LD'' := (D''.withModel μ'').lam) σ.addW) =
      (SE.ic2Add O D D' D'').trans (TensorProduct.congr (TensorProduct.congr
        (ic2Map E'.rk (E'.remodel m') (D'.remodel μ'))
        (ic2Map E''.rk (E''.remodel m'') (D''.remodel μ'')))
        (pairMap (D.remodel μ) (D'.remodel μ') (D''.remodel μ''))) :=
  ic2Add_nat SE.lamAdd _ _ _ _ (SE.lamAdd_remodel σ) _ _ _

end ArithCoh.Deligne.RR.RRBunModel
