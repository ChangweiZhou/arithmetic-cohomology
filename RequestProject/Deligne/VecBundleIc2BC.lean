import RequestProject.Deligne.Ic2BC
import RequestProject.Deligne.VecBundleIc2Bun
import RequestProject.Deligne.VecBundleSESBCLam

/-!
# Base change of `I c²` additivity for short exact sequences of bundles (§9 inputs, F4c)

* `lamBCL E hS : E.lam →ₗ[R] (E.baseChange S hS).lam` (`lamBC` as an `R`-linear map; `λ(E_S)` is an
  `R`-module through `R → S`, file-local instances `lamModR`, `lamTowerR`);
  **`lamBCL_isBaseChange`** (from `bcDetL_isBaseChange`).
* `SES.compat_lamAdd`: `SE_S.lamAdd` is compatible with `SE.lamAdd` along `lamBCL` (from
  `SES.lamAdd_baseChange`).
* **`SES.ic2Add_baseChange`**: `ic2Add SE_S.lamAdd` (`= SE_S.ic2Add O_S D_S D'_S D''_S` by definition)
  is compatible with `ic2Add SE.lamAdd` (`= SE.ic2Add O D D' D''`) along `ic2BC` and
  `(ic2BC ⊗ ic2BC) ⊗ pairLineBC` (from `compat_ic2Add`); **`SES.ic2Add_baseChange_flat`** (flat `E(U₀₁)`).
  Stated with `RR.ic2Add`: elaborating `SES.ic2Add`'s type against `Compat` times out (its
  `AddCommMonoid` instances on `ic2 ⊗ ic2` differ syntactically from the `AddCommGroup` ones).

General: any nontrivial commutative rings `R → S`, any ranks; flat charts of `E''`.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.RR.RRBunModel

open ArithCoh.Deligne.BC

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

/-- `λ` of a bundle over `S` is an `R`-module through `R → S`. -/
local instance lamModR (F : RRBunModel S) : Module R F.lam :=
  Module.compHom F.lam (algebraMap R S)

local instance lamTowerR (F : RRBunModel S) : IsScalarTower R S F.lam :=
  ⟨fun r s x => by
    change (r • s) • x = algebraMap R S r • (s • x)
    rw [Algebra.smul_def, mul_smul]⟩

/-- `λ(E) → λ(E_S)` (`lamBC`, i.e. `bcDet`) as an `R`-linear map. -/
def lamBCL (E : RRBunModel R) (hS : E.self.BCQ S) : E.lam →ₗ[R] (E.baseChange S hS).lam where
  toFun := E.lamBC S hS
  map_add' x y := by
    change bcDet (R := R) S (P0 := E.P0) (P1 := E.P1) (x + y) = bcDet S x + bcDet S y
    rw [← bcDetL_apply, ← bcDetL_apply, ← bcDetL_apply, map_add]
  map_smul' r x := bcDet_smul (R := R) S (P0 := E.P0) (P1 := E.P1) r x

/-- **`λ(E_S) = S ⊗ λ(E)`** through `lamBCL`. -/
theorem lamBCL_isBaseChange (E : RRBunModel R) (hS : E.self.BCQ S) :
    IsBaseChange S (E.lamBCL S hS) :=
  IsBaseChange.of_equiv (bcDetL_isBaseChange (R := R) (S := S) (P0 := E.P0) (P1 := E.P1)
      (p0 := E.p0) (p1 := E.p1)).equiv fun x =>
    ((bcDetL_isBaseChange (R := R) (S := S) (P0 := E.P0) (P1 := E.P1) (p0 := E.p0)
      (p1 := E.p1)).equiv_tmul 1 x).trans ((one_smul S _).trans (bcDetL_apply x))

variable [Nontrivial R] [Nontrivial S] {E' E E'' : RRBunModel R}
  [Module.Flat R E''.E0] [Module.Flat R E''.E1] [Module.Flat R E''.E01]

/-- **`lamAdd` is compatible with base change** along `lamBCL`. -/
theorem SES.compat_lamAdd (SE : SES E' E E'') (hS' : E'.self.BCQ S) (hS : E.self.BCQ S)
    (hS'' : E''.self.BCQ S) (σ : SE.Model E'.self E''.self) (hσ : σ.toModel.BCQ S) :
    Compat (E.lamBCL S hS) (tensorMap (S := S) (E'.lamBCL S hS') (E''.lamBCL S hS''))
      SE.lamAdd (SE.baseChange S hS' hS hS'').lamAdd := by
  have h : Compat (tensorMap (S := S) (E'.lamBCL S hS') (E''.lamBCL S hS'')) (E.lamBCL S hS)
      SE.lamAdd.symm (SE.baseChange S hS' hS hS'').lamAdd.symm := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rw [LinearMap.map_zero, LinearEquiv.map_zero, LinearEquiv.map_zero, LinearMap.map_zero]
    | add x y hx hy => rw [LinearMap.map_add, LinearEquiv.map_add, hx, hy, LinearEquiv.map_add,
        LinearMap.map_add]
    | tmul φ' φ'' =>
      rw [tensorMap_tmul]
      exact (SES.lamAdd_baseChange S SE hS' hS hS'' σ hσ φ' φ'').symm
  intro φ
  have e := h (SE.lamAdd φ)
  rw [LinearEquiv.symm_apply_apply] at e
  rw [← e, LinearEquiv.apply_symm_apply]

variable (O D D' D'' : RRBunModel R)

/-! Instance shortcuts for `ic2 ⊗ ic2` over `R` and over `S`. -/

local instance (r' r'' : ℕ) : AddCommGroup (ic2 R E'.lam O.lam D'.lam r' ⊗[R] ic2 R E''.lam O.lam D''.lam r'') := inferInstance
local instance (r' r'' : ℕ) : Module R (ic2 R E'.lam O.lam D'.lam r' ⊗[R] ic2 R E''.lam O.lam D''.lam r'') := inferInstance
local instance (r' r'' : ℕ) (hS' : E'.self.BCQ S) (hS'' : E''.self.BCQ S) (hO : O.self.BCQ S)
    (hD' : D'.self.BCQ S) (hD'' : D''.self.BCQ S) :
    AddCommGroup (ic2 S (E'.baseChange S hS').lam (O.baseChange S hO).lam
      (D'.baseChange S hD').lam r' ⊗[S] ic2 S (E''.baseChange S hS'').lam (O.baseChange S hO).lam
      (D''.baseChange S hD'').lam r'') := inferInstance
local instance (r' r'' : ℕ) (hS' : E'.self.BCQ S) (hS'' : E''.self.BCQ S) (hO : O.self.BCQ S)
    (hD' : D'.self.BCQ S) (hD'' : D''.self.BCQ S) :
    Module S (ic2 S (E'.baseChange S hS').lam (O.baseChange S hO).lam
      (D'.baseChange S hD').lam r' ⊗[S] ic2 S (E''.baseChange S hS'').lam (O.baseChange S hO).lam
      (D''.baseChange S hD'').lam r'') := inferInstance
local instance (r' r'' : ℕ) (hS' : E'.self.BCQ S) (hS'' : E''.self.BCQ S) (hO : O.self.BCQ S)
    (hD' : D'.self.BCQ S) (hD'' : D''.self.BCQ S) :
    Module R (ic2 S (E'.baseChange S hS').lam (O.baseChange S hO).lam
      (D'.baseChange S hD').lam r' ⊗[S] ic2 S (E''.baseChange S hS'').lam (O.baseChange S hO).lam
      (D''.baseChange S hD'').lam r'') := inferInstance
local instance (r' r'' : ℕ) (hS' : E'.self.BCQ S) (hS'' : E''.self.BCQ S) (hO : O.self.BCQ S)
    (hD' : D'.self.BCQ S) (hD'' : D''.self.BCQ S) :
    IsScalarTower R S (ic2 S (E'.baseChange S hS').lam (O.baseChange S hO).lam
      (D'.baseChange S hD').lam r' ⊗[S] ic2 S (E''.baseChange S hS'').lam (O.baseChange S hO).lam
      (D''.baseChange S hD'').lam r'') := inferInstance

/-- **`I c²` additivity commutes with base change** for a short exact sequence of bundles
(Deligne (9.7.9) over `S`), given one model `σ` of the sequence whose base change stays a
quasi-isomorphism. -/
theorem SES.ic2Add_baseChange (SE : SES E' E E'') (hS' : E'.self.BCQ S) (hS : E.self.BCQ S)
    (hS'' : E''.self.BCQ S) (σ : SE.Model E'.self E''.self) (hσ : σ.toModel.BCQ S)
    (hO : O.self.BCQ S) (hD : D.self.BCQ S) (hD' : D'.self.BCQ S) (hD'' : D''.self.BCQ S) :
    Compat (ic2BC (O.lamBCL_isBaseChange S hO) (E.lamBCL_isBaseChange S hS) (D.lamBCL S hD)
        (E'.rk + E''.rk))
      (tensorMap (S := S) (tensorMap (S := S)
          (ic2BC (O.lamBCL_isBaseChange S hO) (E'.lamBCL_isBaseChange S hS') (D'.lamBCL S hD')
            E'.rk)
          (ic2BC (O.lamBCL_isBaseChange S hO) (E''.lamBCL_isBaseChange S hS'')
            (D''.lamBCL S hD'') E''.rk))
        (pairLineBC (O.lamBCL S hO) (D'.lamBCL_isBaseChange S hD') (D''.lamBCL_isBaseChange S hD'')
          (D.lamBCL S hD)))
      (RR.ic2Add (LO := O.lam) (LD := D.lam) (LD' := D'.lam) (LD'' := D''.lam) (r' := E'.rk)
        (r'' := E''.rk) SE.lamAdd)
      (RR.ic2Add (LO := (O.baseChange S hO).lam) (LD := (D.baseChange S hD).lam)
        (LD' := (D'.baseChange S hD').lam) (LD'' := (D''.baseChange S hD'').lam) (r' := E'.rk)
        (r'' := E''.rk) (SE.baseChange S hS' hS hS'').lamAdd) :=
  compat_ic2Add (O.lamBCL_isBaseChange S hO) (E.lamBCL_isBaseChange S hS)
    (E'.lamBCL_isBaseChange S hS') (E''.lamBCL_isBaseChange S hS'')
    (D'.lamBCL_isBaseChange S hD') (D''.lamBCL_isBaseChange S hD'')
    (SE.compat_lamAdd S hS' hS hS'' σ hσ)

/-- **`I c²` additivity commutes with base change**, for flat `E(U₀₁)`. -/
theorem SES.ic2Add_baseChange_flat [Module.Flat R E.E01] (SE : SES E' E E'') (hS' : E'.self.BCQ S) (hS : E.self.BCQ S)
    (hS'' : E''.self.BCQ S)
    (hO : O.self.BCQ S) (hD : D.self.BCQ S) (hD' : D'.self.BCQ S) (hD'' : D''.self.BCQ S) :
    Compat (ic2BC (O.lamBCL_isBaseChange S hO) (E.lamBCL_isBaseChange S hS) (D.lamBCL S hD)
        (E'.rk + E''.rk))
      (tensorMap (S := S) (tensorMap (S := S)
          (ic2BC (O.lamBCL_isBaseChange S hO) (E'.lamBCL_isBaseChange S hS') (D'.lamBCL S hD')
            E'.rk)
          (ic2BC (O.lamBCL_isBaseChange S hO) (E''.lamBCL_isBaseChange S hS'')
            (D''.lamBCL S hD'') E''.rk))
        (pairLineBC (O.lamBCL S hO) (D'.lamBCL_isBaseChange S hD') (D''.lamBCL_isBaseChange S hD'')
          (D.lamBCL S hD)))
      (RR.ic2Add (LO := O.lam) (LD := D.lam) (LD' := D'.lam) (LD'' := D''.lam) (r' := E'.rk)
        (r'' := E''.rk) SE.lamAdd)
      (RR.ic2Add (LO := (O.baseChange S hO).lam) (LD := (D.baseChange S hD).lam)
        (LD' := (D'.baseChange S hD').lam) (LD'' := (D''.baseChange S hD'').lam) (r' := E'.rk)
        (r'' := E''.rk) (SE.baseChange S hS' hS hS'').lamAdd) :=
  SE.ic2Add_baseChange S O D D' D'' hS' hS hS'' (SE.exists_model E'.self E''.self).some
    ((SE.exists_model E'.self E''.self).some.model.baseChange_of_flat S) hO hD hD' hD''

end ArithCoh.Deligne.RR.RRBunModel
