import RequestProject.Deligne.SymmLocal
import RequestProject.Deligne.Sec8Curve

/-!
# `prComm` on symbols of disjoint moving sections (worker H, 3b)

On a `P1Cover` (connected base), for moving sections `σ` of `L_w` and `τ` of `L_t`:
* `symbE σ t : λ(L_w) ⊗ λ(L_t) ≃ λ(L_{wt}) ⊗ λ𝒪`, the **unit symbol** `⟨σ, 1⟩`, built from
  D3d-2c's **normalized** frame steps `fstep` (model-independent, D3d-2a). S8a's `prSymb` uses the
  un-normalized `GDiv.step` and differs from it by the model-dependent sign of D3d-2a.
* `dSymb σ t m = N_{div σ}(m) · ⟨σ, 1⟩`, Deligne's symbol `⟨σ, m⟩` for a section `m` of
  `L_t|_{div σ}` in the chart-`0` frame.
* `fstep_commute_gen`, `fstep_symm_reindex`, `ext_frames`, `swap_line5`: index and line algebra.
* **`prComm_dSymb`**: if `div σ`, `div τ` are disjoint (`a σ₀ + b τ₀ = 1` in `A₀`), then
  `prComm ⟨σ, τ₀⟩ = (−1)^{deg σ · deg τ} ⟨τ, σ₀⟩`. Proof: D3d-2c's `fstep_commute` and the local
  symbol `commΔ_coprime` (`SymmLocal`). **General** (every `P1Cover`, every pair of disjoint
  moving sections).
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.P1Cover
variable {R : Type u} [CommRing R] {C : P1Cover R} [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

set_option maxRecDepth 8000 in
/-- `fstep_commute` with the bundle indices only propositionally of the required form. -/
lemma fstep_commute_gen {z u : C.A01ˣ} (σ : C.MovSec z) (ξ : C.MovSec u) (y v1 v2 v : C.A01ˣ)
    (e1 : v1 = y * z) (e2 : v2 = y * u) (e : v = (y * z) * u)
    (h1 : (v1 : C.A01) = y * z) (h2 : (v : C.A01) = v1 * u) (h3 : (v2 : C.A01) = y * u)
    (h4 : (v : C.A01) = v2 * z) (φ : (C.L y).lam) (β : σ.Δ) (α : ξ.Δ) :
    (fstep ξ v1 v h2).symm ((fstep σ y v1 h1).symm (φ ⊗ₜ β) ⊗ₜ α) =
      (fstep σ v2 v h4).symm
        (TensorProduct.map (fstep ξ y v2 h3).symm.toLinearMap LinearMap.id
          ((TensorProduct.assoc R _ _ _).symm (φ ⊗ₜ commΔ σ ξ (β ⊗ₜ α)))) := by
  subst e1 e2 e
  exact fstep_commute σ ξ y φ β α

lemma lamOfEq_rfl' (v : C.A01ˣ) (x : (C.L v).lam) : C.lamOfEq (rfl : v = v) x = x := rfl

/-- Reindexing the target of a frame step. -/
lemma fstep_symm_reindex {w : C.A01ˣ} (σ : C.MovSec w) (y v v' : C.A01ˣ) (e : v = v')
    (hv : (v : C.A01) = y * w) (hv' : (v' : C.A01) = y * w) (x : (C.L y).lam ⊗[R] σ.Δ) :
    (fstep σ y v' hv').symm x = C.lamOfEq e ((fstep σ y v hv).symm x) := by
  subst e
  rw [lamOfEq_rfl']

/-- The rotation `(λ₁ ⊗ Δ) ⊗ λ_t ≃ (λ_t ⊗ Δ) ⊗ λ₁`. -/
def rotL (A B D : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup D] [Module R D] : (A ⊗[R] B) ⊗[R] D ≃ₗ[R] (D ⊗[R] B) ⊗[R] A :=
  (TensorProduct.assoc R A B D).trans ((TensorProduct.comm R A (B ⊗[R] D)).trans
    (TensorProduct.congr (TensorProduct.comm R B D) (LinearEquiv.refl R A)))

@[simp] lemma rotL_tmul {A B D : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup D] [Module R D] (a : A) (b : B) (d : D) :
    rotL (R := R) A B D ((a ⊗ₜ b) ⊗ₜ d) = (d ⊗ₜ b) ⊗ₜ a := rfl

lemma mul_val_one (w : C.A01ˣ) : (w : C.A01) = ((1 : C.A01ˣ) : C.A01) * w := by
  rw [Units.val_one, one_mul]

lemma mul_val_swap (w t : C.A01ˣ) : ((w * t : C.A01ˣ) : C.A01) = t * w := by
  rw [Units.val_mul, mul_comm]

/-- **The unit symbol `⟨σ, 1⟩ ∈ ⟨L_w, L_t⟩`** built from the normalized frame steps along a moving
section `σ` of `L_w`: `λ(L_w) ⊗ λ(L_t) → (λ𝒪 ⊗ det σ) ⊗ λ(L_t) → (λ(L_t) ⊗ det σ) ⊗ λ𝒪 →
λ(L_{wt}) ⊗ λ𝒪`. -/
def symbE {w : C.A01ˣ} (σ : C.MovSec w) (t : C.A01ˣ) :
    (C.L w).lam ⊗[R] (C.L t).lam ≃ₗ[R] (C.L (w * t)).lam ⊗[R] (C.L 1).lam :=
  (TensorProduct.congr (fstep σ 1 w (mul_val_one w)) (LinearEquiv.refl R _)).trans
    ((rotL _ _ _).trans
      (TensorProduct.congr (fstep σ t (w * t) (mul_val_swap w t)).symm (LinearEquiv.refl R _)))

lemma symbE_apply {w : C.A01ˣ} (σ : C.MovSec w) (t : C.A01ˣ) (e : (C.L 1).lam) (α : σ.Δ)
    (b : (C.L t).lam) :
    symbE σ t ((fstep σ 1 w (mul_val_one w)).symm (e ⊗ₜ α) ⊗ₜ b) =
      (fstep σ t (w * t) (mul_val_swap w t)).symm (b ⊗ₜ α) ⊗ₜ e := by
  rw [symbE, LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.apply_symm_apply, LinearEquiv.refl_apply, rotL_tmul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]

/-- **Deligne's symbol `⟨σ, m⟩ ∈ ⟨L_w, L_t⟩`** (normalized steps), for a section `m` of
`L_t|_{div σ}` in the chart-`0` frame: `N_{div σ}(m) · ⟨σ, 1⟩`. -/
def dSymb {w : C.A01ˣ} (σ : C.MovSec w) (t : C.A01ˣ) (m : C.A0 ⧸ Ideal.span {σ.s0}) : C.pr w t :=
  Nm σ.hd m • (symbE σ t).toLinearMap

/-- Two maps out of `λ(L_t) ⊗ λ(L_w)` agree if they agree on frame-step preimages. -/
lemma ext_frames {w t : C.A01ˣ} (σ : C.MovSec w) (τ : C.MovSec t) (f g : C.pr t w)
    (h : ∀ (e' : (C.L 1).lam) (β : τ.Δ) (e : (C.L 1).lam) (α : σ.Δ),
      f ((fstep τ 1 t (mul_val_one t)).symm (e' ⊗ₜ β) ⊗ₜ (fstep σ 1 w (mul_val_one w)).symm (e ⊗ₜ α)) =
      g ((fstep τ 1 t (mul_val_one t)).symm (e' ⊗ₜ β) ⊗ₜ (fstep σ 1 w (mul_val_one w)).symm (e ⊗ₜ α))) :
    f = g := by
  let Φ := TensorProduct.congr (fstep τ 1 t (mul_val_one t)).symm (fstep σ 1 w (mul_val_one w)).symm
  have key : f ∘ₗ Φ.toLinearMap = g ∘ₗ Φ.toLinearMap :=
    TensorProduct.ext_fourfold' fun e' β e α => h e' β e α
  refine LinearMap.ext fun z => ?_
  rw [← Φ.apply_symm_apply z]
  exact LinearMap.congr_fun key _

lemma swap_line {M : Type u} [AddCommGroup M] [Module R M] (G : (C.L 1).lam →ₗ[R] M)
    (e e' : (C.L 1).lam) : G e ⊗ₜ[R] e' = G e' ⊗ₜ[R] e := by
  have h := congrArg (TensorProduct.map G LinearMap.id) (Module.Invertible.tmul_comm (R := R)
    (m₁ := e) (m₂ := e'))
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply] using h

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma comp5_apply {E F G H X Y : Type u} [AddCommGroup E] [Module R E] [AddCommGroup F]
    [Module R F] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H] [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] (f1 : H →ₗ[R] Y) (f2 : G ⊗[R] F →ₗ[R] H)
    (f3 : E ⊗[R] X →ₗ[R] G) (e : E) (z : X ⊗[R] F) :
    (f1 ∘ₗ f2 ∘ₗ TensorProduct.map f3 LinearMap.id ∘ₗ (TensorProduct.assoc R E X F).symm.toLinearMap
      ∘ₗ TensorProduct.mk R E (X ⊗[R] F) e) z =
      f1 (f2 (TensorProduct.map f3 LinearMap.id ((TensorProduct.assoc R E X F).symm (e ⊗ₜ z)))) :=
  rfl

lemma prComm_apply (a t : C.A01ˣ) (f : C.pr a t) (y : (C.L t).lam) (x : (C.L a).lam) :
    C.prComm a t f (y ⊗ₜ x) =
      TensorProduct.congr (C.lamOfEq (mul_comm a t)) (LinearEquiv.refl R _) (f (x ⊗ₜ y)) := rfl

lemma prComm_apply_eq {a t : C.A01ˣ} (f : C.pr a t) (y : (C.L t).lam) (x : (C.L a).lam) (c : R)
    (z : (C.L (a * t)).lam) (e : (C.L 1).lam) (h : f (x ⊗ₜ y) = c • (z ⊗ₜ e)) :
    C.prComm a t f (y ⊗ₜ x) = c • (C.lamOfEq (mul_comm a t) z ⊗ₜ e) := by
  rw [prComm_apply, h, LinearEquiv.map_smul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]

lemma dSymb_apply_eq {w t : C.A01ˣ} (σ : C.MovSec w) (m : C.A0 ⧸ Ideal.span {σ.s0})
    (x : (C.L w).lam ⊗[R] (C.L t).lam) (y : (C.L (w * t)).lam ⊗[R] (C.L 1).lam)
    (h : symbE σ t x = y) : dSymb σ t m x = Nm σ.hd m • y := by
  rw [dSymb, LinearMap.smul_apply, LinearEquiv.coe_coe, h]

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma sym_alg {L M : Type u} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    (s n m : R) (hs : s * s = 1) (X Ye Ye' : M) (e e' : L) (hX : m • X = (s * n) • Ye)
    (hsw : Ye ⊗ₜ[R] e' = Ye' ⊗ₜ[R] e) : n • (Ye' ⊗ₜ[R] e) = s • m • (X ⊗ₜ[R] e') := by
  rw [← hsw, ← one_mul n, ← hs, mul_assoc, ← smul_smul, smul_tmul', ← hX, ← smul_tmul']

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma swap_line5 {E F G H X Y : Type u} [AddCommGroup E] [Module R E] [Module.Invertible R E]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (f1 : H ≃ₗ[R] Y)
    (f2 : G ⊗[R] F ≃ₗ[R] H) (f3 : E ⊗[R] X ≃ₗ[R] G) (α : F) (β : X) (e e' : E) :
    f1 (f2 (f3 (e ⊗ₜ β) ⊗ₜ α)) ⊗ₜ[R] e' = f1 (f2 (f3 (e' ⊗ₜ β) ⊗ₜ α)) ⊗ₜ[R] e := by
  have h := congrArg (TensorProduct.map (f1.toLinearMap ∘ₗ f2.toLinearMap ∘ₗ
    (TensorProduct.mk R G F).flip α ∘ₗ f3.toLinearMap ∘ₗ (TensorProduct.mk R E X).flip β)
      LinearMap.id) (Module.Invertible.tmul_comm (R := R) (m₁ := e) (m₂ := e'))
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe] using h

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma comp_flip_apply {E F G H X Y : Type u} [AddCommGroup E] [Module R E] [AddCommGroup F]
    [Module R F] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H] [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] (f1 : H →ₗ[R] Y) (f2 : G ⊗[R] F →ₗ[R] H)
    (f3 : E ⊗[R] X →ₗ[R] G) (α : F) (β : X) (e : E) :
    (f1 ∘ₗ f2 ∘ₗ (TensorProduct.mk R G F).flip α ∘ₗ f3 ∘ₗ (TensorProduct.mk R E X).flip β) e =
      f1 (f2 (f3 (e ⊗ₜ β) ⊗ₜ α)) := rfl

set_option maxRecDepth 8000 in
/-- The commutation of the two orders of steps, with the local symbol inserted. -/
lemma symb_key {w t : C.A01ˣ} (σ : C.MovSec w) (τ : C.MovSec t) {a b : C.A0}
    (hab : a * σ.s0 + b * τ.s0 = 1) (e : (C.L 1).lam) (α : σ.Δ) (β : τ.Δ) :
    Nm τ.hd (Ideal.Quotient.mk _ σ.s0) •
      (fstep τ w (t * w) (mul_val_swap t w)).symm ((fstep σ 1 w (mul_val_one w)).symm (e ⊗ₜ α) ⊗ₜ β) =
      ((-1 : R) ^ (σ.d * τ.d) * Nm σ.hd (Ideal.Quotient.mk _ τ.s0)) •
        C.lamOfEq (mul_comm w t) ((fstep σ t (w * t) (mul_val_swap w t)).symm
          ((fstep τ 1 t (mul_val_one t)).symm (e ⊗ₜ β) ⊗ₜ α)) := by
  have hcomm := fstep_commute_gen σ τ 1 w t (w * t) (one_mul w).symm (one_mul t).symm
    (by rw [one_mul]) (mul_val_one w) (Units.val_mul w t) (mul_val_one t) (mul_val_swap w t) e α β
  have hre := fstep_symm_reindex τ w (w * t) (t * w) (mul_comm w t) (Units.val_mul w t)
    (mul_val_swap t w) ((fstep σ 1 w (mul_val_one w)).symm (e ⊗ₜ α) ⊗ₜ β)
  have hloc := commΔ_coprime σ τ hab α β
  let Ψ : τ.Δ ⊗[R] σ.Δ →ₗ[R] (C.L (t * w)).lam :=
    (C.lamOfEq (mul_comm w t)).toLinearMap ∘ₗ
      (fstep σ t (w * t) (mul_val_swap w t)).symm.toLinearMap ∘ₗ
      TensorProduct.map (fstep τ 1 t (mul_val_one t)).symm.toLinearMap LinearMap.id ∘ₗ
      (TensorProduct.assoc R _ _ _).symm.toLinearMap ∘ₗ TensorProduct.mk R _ _ e
  have hΨ : (fstep τ w (t * w) (mul_val_swap t w)).symm
      ((fstep σ 1 w (mul_val_one w)).symm (e ⊗ₜ α) ⊗ₜ β) = Ψ (commΔ σ τ (α ⊗ₜ β)) := by
    rw [hre, hcomm, comp5_apply]; rfl
  have hΨ1 : Ψ (β ⊗ₜ α) = C.lamOfEq (mul_comm w t) ((fstep σ t (w * t) (mul_val_swap w t)).symm
      ((fstep τ 1 t (mul_val_one t)).symm (e ⊗ₜ β) ⊗ₜ α)) := by
    rw [comp5_apply, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  have hX : Nm τ.hd (Ideal.Quotient.mk _ σ.s0) •
      (fstep τ w (t * w) (mul_val_swap t w)).symm ((fstep σ 1 w (mul_val_one w)).symm (e ⊗ₜ α) ⊗ₜ β) =
      ((-1 : R) ^ (σ.d * τ.d) * Nm σ.hd (Ideal.Quotient.mk _ τ.s0)) •
        C.lamOfEq (mul_comm w t) ((fstep σ t (w * t) (mul_val_swap w t)).symm
          ((fstep τ 1 t (mul_val_one t)).symm (e ⊗ₜ β) ⊗ₜ α)) := by
    rw [hΨ, ← LinearMap.map_smul, hloc, LinearMap.map_smul, hΨ1]
  exact hX

lemma symb_left {w t : C.A01ˣ} (σ : C.MovSec w) (τ : C.MovSec t) (e e' : (C.L 1).lam)
    (α : σ.Δ) (β : τ.Δ) :
    (C.prComm w t (dSymb σ t (Ideal.Quotient.mk _ τ.s0)))
      ((fstep τ 1 t (mul_val_one t)).symm (e' ⊗ₜ β) ⊗ₜ (fstep σ 1 w (mul_val_one w)).symm (e ⊗ₜ α)) =
      Nm σ.hd (Ideal.Quotient.mk _ τ.s0) • (C.lamOfEq (mul_comm w t)
        ((fstep σ t (w * t) (mul_val_swap w t)).symm
          ((fstep τ 1 t (mul_val_one t)).symm (e' ⊗ₜ β) ⊗ₜ α)) ⊗ₜ e) := by
    refine prComm_apply_eq _ _ _ _ _ _ ?_
    exact congrArg (fun z => Nm σ.hd (Ideal.Quotient.mk _ τ.s0) • z) (symbE_apply σ t e α _)

lemma symb_right {w t : C.A01ˣ} (σ : C.MovSec w) (τ : C.MovSec t) (e e' : (C.L 1).lam)
    (α : σ.Δ) (β : τ.Δ) :
    ((((-1 : R) ^ (σ.d * τ.d)) • dSymb τ w (Ideal.Quotient.mk _ σ.s0) : C.pr t w))
      ((fstep τ 1 t (mul_val_one t)).symm (e' ⊗ₜ β) ⊗ₜ (fstep σ 1 w (mul_val_one w)).symm (e ⊗ₜ α)) =
      (-1 : R) ^ (σ.d * τ.d) • Nm τ.hd (Ideal.Quotient.mk _ σ.s0) •
        ((fstep τ w (t * w) (mul_val_swap t w)).symm
          ((fstep σ 1 w (mul_val_one w)).symm (e ⊗ₜ α) ⊗ₜ β) ⊗ₜ e') :=
  (LinearMap.smul_apply _ _ _).trans (congrArg (fun z => (-1 : R) ^ (σ.d * τ.d) • z)
    (dSymb_apply_eq τ _ _ _ (symbE_apply τ w e' β _)))

set_option maxRecDepth 8000 in
lemma symb_swap {w t : C.A01ˣ} (σ : C.MovSec w) (τ : C.MovSec t) (e e' : (C.L 1).lam)
    (α : σ.Δ) (β : τ.Δ) :
    C.lamOfEq (mul_comm w t) ((fstep σ t (w * t) (mul_val_swap w t)).symm
        ((fstep τ 1 t (mul_val_one t)).symm (e ⊗ₜ β) ⊗ₜ α)) ⊗ₜ[R] e' =
      C.lamOfEq (mul_comm w t) ((fstep σ t (w * t) (mul_val_swap w t)).symm
        ((fstep τ 1 t (mul_val_one t)).symm (e' ⊗ₜ β) ⊗ₜ α)) ⊗ₜ[R] e :=
  swap_line5 (C.lamOfEq (mul_comm w t)) (fstep σ t (w * t) (mul_val_swap w t)).symm
    (fstep τ 1 t (mul_val_one t)).symm α β e e'

lemma neg_one_pow_mul_self' (n : ℕ) : ((-1 : R) ^ n) * (-1 : R) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- **The swap `prComm` on symbols of disjoint moving sections** (Weil reciprocity on a
`P1Cover`): `prComm ⟨σ, τ₀|_{div σ}⟩ = (−1)^{deg σ · deg τ} ⟨τ, σ₀|_{div τ}⟩`. -/
theorem prComm_dSymb {w t : C.A01ˣ} (σ : C.MovSec w) (τ : C.MovSec t) {a b : C.A0}
    (hab : a * σ.s0 + b * τ.s0 = 1) :
    C.prComm w t (dSymb σ t (Ideal.Quotient.mk _ τ.s0)) =
      ((-1 : R) ^ (σ.d * τ.d)) • dSymb τ w (Ideal.Quotient.mk _ σ.s0) :=
  ext_frames σ τ _ _ fun e' β e α => (symb_left σ τ e e' α β).trans
    ((sym_alg _ _ _ (neg_one_pow_mul_self' _) _ _ _ e e' (symb_key σ τ hab e α β)
      (symb_swap σ τ e e' α β)).trans (symb_right σ τ e e' α β).symm)

end ArithCoh.Deligne.P1Cover
