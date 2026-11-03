import RequestProject.Deligne.RRChart
import RequestProject.Deligne.Remodel

/-!
# Rank-`r` chart bundles and `λ(E) = det Rf_* E` (§9 inputs, B1)

The determinant machinery of D1/D1c/D1d/D4b-1 (`cech2`, `IsQIso`, `modelIso`, `fpP0`,
`exists_universal_model`) never uses the rank of the chart modules: it is stated for arbitrary
`R`-modules. This file packages it for vector bundles of any rank on top of the chart-track
interface `RR.RRBunModel` (RRChart, worker A), so that the 9.9 assembly consumes it directly.

* `RRBunModel.Model E`: another perfect model of the Čech complex of `E`; `withModel`.
* **`RRBunModel.cmp m m'`**: `λ` computed on two models, D1c's `modelIso`; `cmp_self`,
  `cmp_trans` (the cocycle condition). `remodel` is `cmp` from the given model.
* **`RRBunModel.baseChange S E hS`**: the base-changed Čech data `S ⊗ E(Uᵢ)` with the
  base-changed model (`hS`: it stays a quasi-isomorphism; automatic if `E(U₀₁)` is flat,
  `baseChangeFlat`). `bcDet` (`lamBC`) is `λ(E) → λ(E_S)`, and **`cmp_baseChange`**: it commutes with the
  change of model, so `λ` commutes with base change independently of the model.
* `Model.bc`: the base change of a model, as a model of `C(E_S)`; `cmp_baseChange_flat`.

`VecBundleChart` adds rank-`r` chart bundles (`VBun`) and Mumford's universal model.

All general: any commutative ring (nontrivial where determinants are compared), any rank.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne

namespace RR.RRBunModel

variable {R : Type u} [CommRing R]

/-- **Another perfect model** `P → C(E)` of the Čech complex of `E`. -/
structure Model (E : RRBunModel R) where
  P0 : Type u
  P1 : Type u
  [iP0 : AddCommGroup P0] [mP0 : Module R P0] [fP0 : Module.Finite R P0]
  [pP0 : Module.Projective R P0]
  [iP1 : AddCommGroup P1] [mP1 : Module R P1] [fP1 : Module.Finite R P1]
  [pP1 : Module.Projective R P1]
  dP : P0 →ₗ[R] P1
  u0 : P0 →ₗ[R] E.E0 × E.E1
  u1 : P1 →ₗ[R] E.E01
  model : IsQIso dP (cech2 E.r0 E.r1) u0 u1
  p0 : ℕ
  p1 : ℕ
  hP0 : HasRank (R := R) P0 p0
  hP1 : HasRank (R := R) P1 p1

attribute [instance] Model.iP0 Model.mP0 Model.fP0 Model.pP0 Model.iP1 Model.mP1 Model.fP1
  Model.pP1

/-- The given model of `E`. -/
abbrev self (E : RRBunModel R) : E.Model where
  P0 := E.P0
  P1 := E.P1
  dP := E.dP
  u0 := E.u0
  u1 := E.u1
  model := E.model
  p0 := E.p0
  p1 := E.p1
  hP0 := E.hP0
  hP1 := E.hP1

/-- **`E` with the model `m`** (the Čech data and the rank are unchanged). -/
abbrev withModel (E : RRBunModel R) (m : E.Model) : RRBunModel R where
  rk := E.rk
  E0 := E.E0
  E1 := E.E1
  E01 := E.E01
  r0 := E.r0
  r1 := E.r1
  P0 := m.P0
  P1 := m.P1
  dP := m.dP
  u0 := m.u0
  u1 := m.u1
  model := m.model
  p0 := m.p0
  p1 := m.p1
  hP0 := m.hP0
  hP1 := m.hP1

/-- `λ` on the model `m`: `Hom(det P¹, det P⁰)`; it is `(E.withModel m).lam` (`rfl`). -/
abbrev Model.lam {E : RRBunModel R} (m : E.Model) : Type u := detCx (R := R) m.P0 m.P1 m.p0 m.p1

variable [Nontrivial R]

/-- **`λ(E)` computed on two models**: D1c's canonical `modelIso`. -/
def cmp (E : RRBunModel R) (m m' : E.Model) : m.lam ≃ₗ[R] m'.lam :=
  modelIso m.model m'.model m.hP0 m.hP1 m'.hP0 m'.hP1

/-- `λ(E)` on the given model and on `m`. -/
def remodel (E : RRBunModel R) (m : E.Model) : E.lam ≃ₗ[R] (E.withModel m).lam :=
  E.cmp E.self m

theorem cmp_self (E : RRBunModel R) (m : E.Model) (φ : m.lam) :
    E.cmp m m φ = φ :=
  modelIso_self m.model m.hP0 m.hP1 φ

/-- **The cocycle condition**: the identifications of `λ(E)` on different models are
compatible, so `λ(E)` is independent of the model. -/
theorem cmp_trans (E : RRBunModel R) (m m' m'' : E.Model) (φ : m.lam) :
    E.cmp m' m'' (E.cmp m m' φ) = E.cmp m m'' φ := by
  have h := modelIso_trans m.model m'.model m''.model m.hP0 m.hP1 m'.hP0 m'.hP1 m''.hP0 m''.hP1 φ
  exact h

/-! ### Base change -/

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]

omit [Nontrivial R] in
lemma cech2_bc_comm (E : RRBunModel R) :
    (LinearEquiv.refl S (S ⊗[R] E.E01)).toLinearMap ∘ₗ (cech2 E.r0 E.r1).baseChange S =
      cech2 (E.r0.baseChange S) (E.r1.baseChange S) ∘ₗ
        (TensorProduct.prodRight R S S E.E0 E.E1).toLinearMap := by
  rw [cech2_baseChange]; rfl

/-- The base change of a model of `C(E)` is a model of `C(E_S)`, provided it stays a
quasi-isomorphism. -/
abbrev Model.baseChange {E : RRBunModel R} (m : E.Model)
    (hS : IsQIso (m.dP.baseChange S) ((cech2 E.r0 E.r1).baseChange S) (m.u0.baseChange S)
      (m.u1.baseChange S)) :
    IsQIso (m.dP.baseChange S) (cech2 (E.r0.baseChange S) (E.r1.baseChange S))
      ((TensorProduct.prodRight R S S E.E0 E.E1).toLinearMap ∘ₗ m.u0.baseChange S)
      ((LinearEquiv.refl S (S ⊗[R] E.E01)).toLinearMap ∘ₗ m.u1.baseChange S) :=
  hS.comp (isQIso_of_iso _ _ (cech2_bc_comm S E))

/-- **The base change `E_S`** of `E` along `R → S`: Čech data `S ⊗ E(U₀)`, `S ⊗ E(U₁)`,
`S ⊗ E(U₀₁)` (the Čech form of the pullback, `cech2_baseChange`) and the base-changed model,
which is assumed to stay a quasi-isomorphism (`hS`). -/
def baseChange (E : RRBunModel R)
    (hS : IsQIso (E.dP.baseChange S) ((cech2 E.r0 E.r1).baseChange S) (E.u0.baseChange S)
      (E.u1.baseChange S)) : RRBunModel S where
  rk := E.rk
  E0 := S ⊗[R] E.E0
  E1 := S ⊗[R] E.E1
  E01 := S ⊗[R] E.E01
  r0 := E.r0.baseChange S
  r1 := E.r1.baseChange S
  P0 := S ⊗[R] E.P0
  P1 := S ⊗[R] E.P1
  dP := E.dP.baseChange S
  u0 := (TensorProduct.prodRight R S S E.E0 E.E1).toLinearMap ∘ₗ E.u0.baseChange S
  u1 := (LinearEquiv.refl S (S ⊗[R] E.E01)).toLinearMap ∘ₗ E.u1.baseChange S
  model := Model.baseChange S E.self hS
  p0 := E.p0
  p1 := E.p1
  hP0 := E.hP0.baseChange S
  hP1 := E.hP1.baseChange S

/-- `E_S` for flat `E(U₀₁)`: every model is universal (D1d). -/
abbrev baseChangeFlat (E : RRBunModel R) [Module.Flat R E.E01] : RRBunModel S :=
  E.baseChange S (E.model.baseChange_of_flat S)

/-- **`λ(E) → λ(E_S)`**: D1c's `bcDet`. -/
def lamBC (E : RRBunModel R)
    (hS : IsQIso (E.dP.baseChange S) ((cech2 E.r0 E.r1).baseChange S) (E.u0.baseChange S)
      (E.u1.baseChange S)) (φ : E.lam) : (E.baseChange S hS).lam :=
  bcDet (R := R) S (P0 := E.P0) (P1 := E.P1) φ



/-- A model `m` of `C(E)`, base changed, as a model of `C(E_S)`. -/
abbrev Model.bc {E : RRBunModel R}
    {hS : IsQIso (E.dP.baseChange S) ((cech2 E.r0 E.r1).baseChange S) (E.u0.baseChange S)
      (E.u1.baseChange S)} (m : E.Model)
    (hm : IsQIso (m.dP.baseChange S) ((cech2 E.r0 E.r1).baseChange S) (m.u0.baseChange S)
      (m.u1.baseChange S)) : (E.baseChange S hS).Model where
  P0 := S ⊗[R] m.P0
  P1 := S ⊗[R] m.P1
  dP := m.dP.baseChange S
  u0 := (TensorProduct.prodRight R S S E.E0 E.E1).toLinearMap ∘ₗ m.u0.baseChange S
  u1 := (LinearEquiv.refl S (S ⊗[R] E.E01)).toLinearMap ∘ₗ m.u1.baseChange S
  model := Model.baseChange S m hm
  p0 := m.p0
  p1 := m.p1
  hP0 := m.hP0.baseChange S
  hP1 := m.hP1.baseChange S



/-- **`λ` commutes with base change, independently of the model.** For two models `m`, `m'` of
`C(E)` that stay quasi-isomorphisms after base change, `bcDet` intertwines the comparison of
`λ(E)` on `m`, `m'` with the comparison of `λ(E_S)` on the base-changed models. -/
theorem cmp_baseChange [Nontrivial S] (E : RRBunModel R)
    (hS : IsQIso (E.dP.baseChange S) ((cech2 E.r0 E.r1).baseChange S) (E.u0.baseChange S)
      (E.u1.baseChange S)) (m m' : E.Model)
    (hm : IsQIso (m.dP.baseChange S) ((cech2 E.r0 E.r1).baseChange S) (m.u0.baseChange S)
      (m.u1.baseChange S))
    (hm' : IsQIso (m'.dP.baseChange S) ((cech2 E.r0 E.r1).baseChange S) (m'.u0.baseChange S)
      (m'.u1.baseChange S)) (φ : m.lam) :
    bcDet (R := R) S (E.cmp m m' φ) =
      (E.baseChange S hS).cmp (Model.bc S (hS := hS) m hm) (Model.bc S (hS := hS) m' hm')
        (bcDet (R := R) S φ) := by
  unfold cmp
  rw [modelIso_compIso hm hm' _ _ (cech2_bc_comm S E)]
  exact modelIso_baseChange S m.model m'.model hm hm' m.hP0 m.hP1 m'.hP0 m'.hP1 φ

/-- **Flat case**: `λ` commutes with base change for every pair of models. -/
theorem cmp_baseChange_flat [Nontrivial S] (E : RRBunModel R) [Module.Flat R E.E01] (m m' : E.Model)
    (φ : m.lam) :
    bcDet (R := R) S (E.cmp m m' φ) =
      (E.baseChangeFlat S).cmp (Model.bc S m (m.model.baseChange_of_flat S))
        (Model.bc S m' (m'.model.baseChange_of_flat S)) (bcDet (R := R) S φ) :=
  cmp_baseChange S E _ m m' _ _ φ

end BaseChange

end RR.RRBunModel

end ArithCoh.Deligne
