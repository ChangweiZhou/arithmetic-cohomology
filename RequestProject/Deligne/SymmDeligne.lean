import RequestProject.Deligne.SymmSwap

/-!
# Deligne's symmetry on `P1Cover`s; `prSymm` with true degrees is Deligne's (worker H, 3b)

* `IsDeligneSymm w t f`: **Deligne's symmetry (§6.2), characterized on symbols**: `f` sends
  `⟨σ, τ|_{div σ}⟩ ↦ ⟨τ, σ|_{div τ}⟩` for every pair of moving sections with disjoint divisors
  (symbols `dSymb`, normalized steps).
* `prSymmDeg w t = (−1)^{deg L_w · deg L_t} · prComm` (degrees from `Degree`).
* **`prSymmDeg_isDeligneSymm`**: it is Deligne's symmetry, for all `w`, `t`.
* `prSymm_eq_prSymmDeg`, **`prSymm_isDeligneSymm`**: S8a's `prSymm w t m n` with
  `m = deg L_w`, `n = deg L_t` is Deligne's symmetry.
* `isUnit_Nm_of_coprime`, `exists_smul_symbE`, **`isDeligneSymm_unique`**: the characterization
  determines the isomorphism as soon as one disjoint pair exists.

General: every `P1Cover` over a connected base, all chart-trivial `L_w`, `L_t`. Not proved: that
every `(w, t)` admits a disjoint pair of moving sections (a moving lemma with avoidance), so
uniqueness is stated relative to one such pair.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.P1Cover
variable {R : Type u} [CommRing R] {C : P1Cover R} [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

variable (C) in
/-- **Deligne's symmetry, characterized on symbols** (§6.2): an isomorphism
`⟨L_w, L_t⟩ ≃ ⟨L_t, L_w⟩` sending `⟨σ, τ|_{div σ}⟩ ↦ ⟨τ, σ|_{div τ}⟩` for every pair of moving
sections with disjoint divisors. -/
def IsDeligneSymm (w t : C.A01ˣ) (f : C.pr w t ≃ₗ[R] C.pr t w) : Prop :=
  ∀ (σ : C.MovSec w) (τ : C.MovSec t) (a b : C.A0), a * σ.s0 + b * τ.s0 = 1 →
    f (dSymb σ t (Ideal.Quotient.mk _ τ.s0)) = dSymb τ w (Ideal.Quotient.mk _ σ.s0)

variable (C) in
/-- `prSymm` with the **true degrees**: `(−1)^{deg L_w · deg L_t} · prComm`. -/
def prSymmDeg (w t : C.A01ˣ) : C.pr w t ≃ₗ[R] C.pr t w :=
  (C.prComm w t).trans (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (C.degL w * C.degL t)))

lemma neg_one_zpow_natCast (m n : ℕ) :
    (((-1 : Rˣ) ^ ((m : ℤ) * (n : ℤ)) : Rˣ) : R) = (-1 : R) ^ (m * n) := by
  rw [← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- **`prSymm` with its degrees computed is Deligne's symmetry** (Weil reciprocity on
`P1Cover`s, `prComm_dSymb`, and `deg L_w = deg div σ`, `degL_mov`). -/
theorem prSymmDeg_isDeligneSymm (w t : C.A01ˣ) : C.IsDeligneSymm w t (C.prSymmDeg w t) := by
  intro σ τ a b hab
  have hu : ∀ (u : Rˣ) (x : C.pr t w), LinearEquiv.smulOfUnit u x = u • x := fun _ _ => rfl
  rw [prSymmDeg, LinearEquiv.trans_apply, prComm_dSymb σ τ hab, hu,
    degL_mov σ, degL_mov τ, Units.smul_def, neg_one_zpow_natCast, smul_smul,
    neg_one_pow_mul_self', one_smul]

/-- G's `prSymm` (S8a) with `m = deg L_w`, `n = deg L_t` is `prSymmDeg`. -/
theorem prSymm_eq_prSymmDeg (w t : C.A01ˣ) (m n : ℕ) (hm : (m : ℤ) = C.degL w)
    (hn : (n : ℤ) = C.degL t) : C.prSymm w t m n = C.prSymmDeg w t := by
  rw [prSymm, prSymmDeg, ← hm, ← hn, ← Nat.cast_mul, zpow_natCast]

/-- **S8a's `prSymm` with its degrees computed is Deligne's symmetry.** -/
theorem prSymm_isDeligneSymm (w t : C.A01ˣ) (m n : ℕ) (hm : (m : ℤ) = C.degL w)
    (hn : (n : ℤ) = C.degL t) : C.IsDeligneSymm w t (C.prSymm w t m n) := by
  rw [prSymm_eq_prSymmDeg w t m n hm hn]; exact prSymmDeg_isDeligneSymm w t

/-- The norm of `τ₀` on `div σ` is a unit when the divisors are disjoint. -/
lemma isUnit_Nm_of_coprime {w t : C.A01ˣ} (σ : C.MovSec w) (τ : C.MovSec t) {a b : C.A0}
    (hab : a * σ.s0 + b * τ.s0 = 1) : IsUnit (Nm σ.hd (Ideal.Quotient.mk (Ideal.span {σ.s0}) τ.s0)) := by
  refine IsUnit.of_mul_eq_one (Nm σ.hd (Ideal.Quotient.mk _ b)) ?_
  have h0 : Ideal.Quotient.mk (Ideal.span {σ.s0}) σ.s0 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h1 : Ideal.Quotient.mk (Ideal.span {σ.s0}) τ.s0 * Ideal.Quotient.mk _ b = 1 := by
    rw [← map_mul, show τ.s0 * b = 1 - a * σ.s0 by linear_combination hab, map_sub, map_one,
      map_mul, h0, mul_zero, sub_zero]
  rw [← Nm_mul, h1, Nm_one]

/-- Every element of `⟨L_w, L_t⟩` is a multiple of the unit symbol `⟨σ, 1⟩`. -/
lemma exists_smul_symbE {w t : C.A01ˣ} (σ : C.MovSec w) (φ : C.pr w t) :
    ∃ c : R, φ = c • (symbE σ t).toLinearMap := by
  haveI := cbun_lam_tensor_invertible (C.L w) (C.L t)
  obtain ⟨c, hc⟩ := (endLineEquiv ((C.L w).lam ⊗[R] (C.L t).lam)).surjective
    ((symbE σ t).symm.toLinearMap ∘ₗ φ)
  refine ⟨c, LinearMap.ext fun x => ?_⟩
  have := LinearMap.congr_fun hc x
  rw [endLineEquiv_apply', LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe] at this
  rw [LinearMap.smul_apply, LinearEquiv.coe_coe, ← LinearEquiv.map_smul, this,
    LinearEquiv.apply_symm_apply]

/-- **Deligne's symmetry is unique** once one pair of disjoint moving sections exists: two
isomorphisms with the symbol property agree. -/
theorem isDeligneSymm_unique {w t : C.A01ˣ} {f g : C.pr w t ≃ₗ[R] C.pr t w}
    (hf : C.IsDeligneSymm w t f) (hg : C.IsDeligneSymm w t g) (σ : C.MovSec w) (τ : C.MovSec t)
    {a b : C.A0} (hab : a * σ.s0 + b * τ.s0 = 1) : f = g := by
  obtain ⟨u, hu⟩ := isUnit_Nm_of_coprime σ τ hab
  have he : f (symbE σ t).toLinearMap = g (symbE σ t).toLinearMap := by
    have h := (hf σ τ a b hab).trans (hg σ τ a b hab).symm
    rw [dSymb, LinearEquiv.map_smul, LinearEquiv.map_smul, ← hu] at h
    have h2 := congrArg (fun z => ((u⁻¹ : Rˣ) : R) • z) h
    simpa only [smul_smul, Units.inv_mul, one_smul] using h2
  refine LinearEquiv.ext fun φ => ?_
  obtain ⟨c, rfl⟩ := exists_smul_symbE σ φ
  rw [LinearEquiv.map_smul, LinearEquiv.map_smul, he]

end ArithCoh.Deligne.P1Cover
