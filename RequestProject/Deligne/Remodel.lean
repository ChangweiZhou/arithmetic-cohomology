import RequestProject.Deligne.DivisorCanonModels

/-!
# Changing the models of the bundles in a divisor step (D3d-4, part 1)

Over any nontrivial commutative ring `R`.

* `modelIso_compIso`: D1c's `modelIso` is unchanged when both models are composed with the same
  isomorphism of the target complex.
* `CBun.Model`, `CBun.withModel`: another perfect model of the Čech complex of a two-chart
  bundle; the bundle with that model (same chart data). `CBun.remodel : λ(B) ≃ λ(B with m)` is
  `modelIso`.
* `IsTwist.remodel`: a twist `B' = B(−D)` stays a twist for any models.
* **`divStepN`**: D3b-1's divisor step normalized by `(−1)^{n'·deg D}`, `n'` the window of the
  model of `B(−D)`; **`divStepN_remodel_equiv`**, `divStepN_remodel`: it commutes with `remodel`
  for every change of the models of `B` and `B(−D)` (from D3d-3b's `divisorDetOfModels_canon`).
-/

noncomputable section
open TensorProduct Module
universe u
namespace ArithCoh.Deligne

section ModelComp
variable {R : Type u} [CommRing R] [Nontrivial R]
  {P0 P1 Q0 Q1 C0 C1 C0' C1' : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1]
  [Module R P1] [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup C0'] [Module R C0'] [AddCommGroup C1'] [Module R C1']
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {dC : C0 →ₗ[R] C1} {dC' : C0' →ₗ[R] C1'}
  {u0 : P0 →ₗ[R] C0} {u1 : P1 →ₗ[R] C1} {v0 : Q0 →ₗ[R] C0} {v1 : Q1 →ₗ[R] C1}

omit [Nontrivial R] [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1]
  [Module.Projective R P1] [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1]
  [Module.Projective R Q1] in
/-- A lift between two models stays a lift after an isomorphism of the target complex. -/
lemma IsLift.compIso {g0 : P0 →ₗ[R] Q0} {g1 : P1 →ₗ[R] Q1}
    (hl : IsLift d d' dC u0 u1 v0 v1 g0 g1) (e0 : C0 ≃ₗ[R] C0') (e1 : C1 ≃ₗ[R] C1')
    (hc : e1.toLinearMap ∘ₗ dC = dC' ∘ₗ e0.toLinearMap) :
    IsLift d d' dC' (e0.toLinearMap ∘ₗ u0) (e1.toLinearMap ∘ₗ u1) (e0.toLinearMap ∘ₗ v0)
      (e1.toLinearMap ∘ₗ v1) g0 g1 where
  comm := hl.comm
  htpy := by
    obtain ⟨h, h0, h1⟩ := hl.htpy
    refine ⟨e0.toLinearMap ∘ₗ h, ?_, ?_⟩
    · rw [h0, LinearMap.comp_add]; rfl
    · rw [h1, LinearMap.comp_add]
      refine congrArg₂ (· + ·) rfl ?_
      rw [← LinearMap.comp_assoc, hc]; rfl

/-- **`modelIso` is unchanged by an isomorphism of the target complex.** -/
theorem modelIso_compIso (hu : IsQIso d dC u0 u1) (hv : IsQIso d' dC v0 v1)
    (e0 : C0 ≃ₗ[R] C0') (e1 : C1 ≃ₗ[R] C1') (hc : e1.toLinearMap ∘ₗ dC = dC' ∘ₗ e0.toLinearMap)
    {p0 p1 q0 q1 : ℕ} (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1)
    (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (φ : detCx (R := R) P0 P1 p0 p1) :
    modelIso (hu.comp (isQIso_of_iso e0 e1 hc)) (hv.comp (isQIso_of_iso e0 e1 hc))
      hP0 hP1 hQ0 hQ1 φ = modelIso hu hv hP0 hP1 hQ0 hQ1 φ := by
  obtain ⟨g0, g1, hl⟩ := IsLift.exists hu hv
  rw [modelIso_eq hu hv hl, modelIso_eq _ _ (hl.compIso e0 e1 hc)]

end ModelComp

lemma smulOfUnit_apply' {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] (a : Rˣ) (y : M) :
    LinearEquiv.smulOfUnit a y = (a : R) • y := rfl

/-- A unit scalar commutes with any linear equivalence. -/
lemma trans_smulOfUnit_comm {R M N P : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] (e : M ≃ₗ[R] N) (f : N ≃ₗ[R] P)
    (a : Rˣ) : (e.trans (LinearEquiv.smulOfUnit a)).trans f = (e.trans f).trans (LinearEquiv.smulOfUnit a) :=
  LinearEquiv.ext fun x => by
    simp only [LinearEquiv.trans_apply, smulOfUnit_apply', LinearEquiv.map_smul]

variable {R : Type u} [CommRing R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1]
  [Algebra R A1]

namespace CBun

/-- **Another perfect model** `P → C(B)` of the Čech complex of `B`, with `P¹ = Rⁿ`. -/
structure Model (B : CBun R A0 A1) where
  P0 : Type u
  [iP0 : AddCommGroup P0] [mP0 : Module R P0] [fP0 : Module.Finite R P0]
  [pP0 : Module.Projective R P0]
  n : ℕ
  dP : P0 →ₗ[R] (Fin n → R)
  u0 : P0 →ₗ[R] B.M0 × B.M1
  u1 : (Fin n → R) →ₗ[R] B.M01
  model : IsQIso dP (cech2 B.r0 B.r1) u0 u1
  p0 : ℕ
  hP0 : HasRank (R := R) P0 p0

attribute [instance] Model.iP0 Model.mP0 Model.fP0 Model.pP0

/-- **`B` with the model `m`** (the chart data are unchanged). -/
abbrev withModel (B : CBun R A0 A1) (m : B.Model) : CBun R A0 A1 where
  M0 := B.M0
  M1 := B.M1
  M01 := B.M01
  fr0 := B.fr0
  fr1 := B.fr1
  r0 := B.r0
  r1 := B.r1
  P0 := m.P0
  n := m.n
  dP := m.dP
  u0 := m.u0
  u1 := m.u1
  model := m.model
  p0 := m.p0
  hP0 := m.hP0

variable [Nontrivial R]

/-- **`λ(B)` computed on two models**: D1c's `modelIso`. -/
def remodel (B : CBun R A0 A1) (m : B.Model) : B.lam ≃ₗ[R] (B.withModel m).lam :=
  modelIso B.model m.model B.hP0 (hasRank_of_basis (Pi.basisFun R _)) m.hP0
    (hasRank_of_basis (Pi.basisFun R _))

end CBun

/-- A twist `B' = B(−D)` is a twist for any models. -/
def IsTwist.remodel {D : EffDiv R A0} {B B' : CBun R A0 A1} (h : IsTwist D B B') (m : B.Model)
    (m' : B'.Model) : IsTwist D (B.withModel m) (B'.withModel m') :=
  ⟨h.τ0, h.τ1, h.hτ⟩

variable [Nontrivial R] (D : EffDiv R A0)

/-- **The normalized divisor step** `(−1)^{n'·deg D}·divStep`, `n'` the window of `B(−D)`. -/
def divStepN {B B' : CBun R A0 A1} (h : IsTwist D B B') :
    B.lam ≃ₗ[R] B'.lam ⊗[R] (⋀[R]^D.deg (A0 ⧸ Ideal.span {D.f}) ⊗[R] D.pairing B.M0) :=
  (divStep D h : B.lam ≃ₗ[R]
      B'.lam ⊗[R] (⋀[R]^D.deg (A0 ⧸ Ideal.span {D.f}) ⊗[R] D.pairing B.M0)) ≪≫ₗ
    LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (B'.n * D.deg))

lemma divStepN_apply {B B' : CBun R A0 A1} (h : IsTwist D B B') (x : B.lam) :
    divStepN D h x = (-1 : R) ^ (B'.n * D.deg) • divStep D h x := by
  change ((-1 : Rˣ) ^ (B'.n * D.deg)) • divStep D h x = _
  rw [Units.smul_def]; simp

-- The last step transports `key'` from the `detCx` world to the `CBun.lam` world; this one-time
-- comparison of the two instance paths (the same one `divStep` pays) needs more than the default.
set_option maxHeartbeats 1000000 in
/-- **The normalized divisor step is independent of the models** of `B` and `B(−D)`, as an
equality of equivalences (the comparison is made in the `detCx` world, then transported once). -/
theorem divStepN_remodel_equiv {B B' : CBun R A0 A1} (h : IsTwist D B B') (m : B.Model)
    (m' : B'.Model) :
    (B.remodel m).trans (divStepN D (h.remodel m m')) =
      (divStepN D h).trans (TensorProduct.congr (B'.remodel m') (LinearEquiv.refl R _)) := by
  have he : modelIso (B'.model.comp (isQIso_of_iso h.τ0 h.τ1 h.hτ))
      (m'.model.comp (isQIso_of_iso h.τ0 h.τ1 h.hτ)) B'.hP0 (hasRank_of_basis (Pi.basisFun R _))
      m'.hP0 (hasRank_of_basis (Pi.basisFun R _)) =
      modelIso B'.model m'.model B'.hP0 (hasRank_of_basis (Pi.basisFun R _))
      m'.hP0 (hasRank_of_basis (Pi.basisFun R _)) :=
    LinearEquiv.ext (modelIso_compIso B'.model m'.model h.τ0 h.τ1 h.hτ B'.hP0
        (hasRank_of_basis (Pi.basisFun R _)) m'.hP0 (hasRank_of_basis (Pi.basisFun R _)))
  have key' : (modelIso B.model m.model B.hP0 (hasRank_of_basis (Pi.basisFun R _)) m.hP0
      (hasRank_of_basis (Pi.basisFun R _))).trans
      ((divisorDetOfModels D B.r0 B.r1 (Pi.basisFun R (Fin m'.n))
        (m'.model.comp (isQIso_of_iso h.τ0 h.τ1 h.hτ)) m.model m.hP0
        (hasRank_of_basis (Pi.basisFun R _)) m'.hP0 (hasRank_of_basis (Pi.basisFun R _))
        (hasRank_frD D B)).trans (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (m'.n * D.deg)))) =
      ((divisorDetOfModels D B.r0 B.r1 (Pi.basisFun R (Fin B'.n))
        (B'.model.comp (isQIso_of_iso h.τ0 h.τ1 h.hτ)) B.model B.hP0
        (hasRank_of_basis (Pi.basisFun R _)) B'.hP0 (hasRank_of_basis (Pi.basisFun R _))
        (hasRank_frD D B)).trans
      (TensorProduct.congr (modelIso B'.model m'.model B'.hP0 (hasRank_of_basis (Pi.basisFun R _))
        m'.hP0 (hasRank_of_basis (Pi.basisFun R _))) (LinearEquiv.refl R _))).trans
        (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (B'.n * D.deg))) := by
    refine LinearEquiv.ext fun x => ?_
    have key := divisorDetOfModels_canon D B.r0 B.r1
      (B'.model.comp (isQIso_of_iso h.τ0 h.τ1 h.hτ)) B.model B.hP0
      (hasRank_of_basis (Pi.basisFun R _)) B'.hP0 (hasRank_of_basis (Pi.basisFun R _))
      (hasRank_frD D B) (m'.model.comp (isQIso_of_iso h.τ0 h.τ1 h.hτ)) m.model m.hP0
      (hasRank_of_basis (Pi.basisFun R _)) m'.hP0 (hasRank_of_basis (Pi.basisFun R _))
      (Pi.basisFun R (Fin B'.n)) (Pi.basisFun R (Fin m'.n)) x
    simp only [LinearEquiv.trans_apply, smulOfUnit_apply', Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one]
    exact key.symm.trans (congrArg (fun r => (-1 : R) ^ (B'.n * D.deg) • r)
      (congrArg (fun e => TensorProduct.congr e (LinearEquiv.refl R _) _) he))
  unfold divStepN
  rw [trans_smulOfUnit_comm]
  unfold divStep CBun.remodel
  exact key'

/-- **The normalized divisor step is independent of the models**, elementwise. -/
theorem divStepN_remodel {B B' : CBun R A0 A1} (h : IsTwist D B B') (m : B.Model) (m' : B'.Model)
    (x : B.lam) :
    divStepN D (h.remodel m m') (B.remodel m x) =
      TensorProduct.congr (B'.remodel m') (LinearEquiv.refl R _) (divStepN D h x) :=
  LinearEquiv.congr_fun (divStepN_remodel_equiv D h m m') x

end ArithCoh.Deligne
