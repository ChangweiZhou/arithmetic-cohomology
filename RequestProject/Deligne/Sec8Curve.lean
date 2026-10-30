import RequestProject.Deligne.MumfordTheta

/-!
# §8 for curves (`N = 1`) on `P1Cover`s: the symmetry sign of 8.4 and (8.1.1) (worker G, S8a)

Deligne §8 is the relative-dimension-`N` version of §6. For curves (`N = 1`) only:

* **The sign of 8.4 / 6.2.** The translation's formula for `n` in 8.4 is garbled (it has a term of
  cohomological degree `N + 1` and a factor `½`). The correct exponent is
  `n = ∫_{X/S} c¹(Lᵢ) ∏_{k ≠ i,j} c¹(L_k)`, the degree of `Lᵢ` on the curve cut out by the
  other `L_k`; for `N = 1` this is `n = deg L`, which is §6.2's `(−1)^{deg L}`.
  On the branch, `prComm` (D3b-1 `pairDetComm`) is the **ungraded** swap. `prComm_self`:
  **it is the identity on `⟨L_t, L_t⟩`** (Mathlib's `tensorProductComm_eq_refl` for invertible
  modules). So `prComm` is *not* Deligne's symmetry when `deg L` is odd. `prSymm a t m n` inserts
  the sign `(−1)^{m n}` (degrees supplied by the caller; `P1Cover` has no degree function) and
  `prSymm_self` gives `(−1)^n` on the diagonal. That `prSymm` with `m = deg L_a`, `n = deg L_t`
  agrees with the symbol-side symmetry under (7.2.1) is **not proved** here; on `ℙ¹_S` the
  symbol side is D3's `symmetry_sign` / `weil_reciprocity` (sign `(−1)^{deg f · deg g}`).
* **(8.1.1) in `C.pr` form.** For a moving section `σ` of `L_w`, `D = div σ`:
  `prDiv σ t : ⟨L_w, L_t⟩ ≃ N_{D/S}(L_t|_D)` (D3b-2 `pairDetGDiv` along `secDiv`/`sDiv`, then the
  chart frames `sV`); the symbol `prSymb σ t m`; **`prSymb_mul`**: `⟨σ, f m⟩ = N_D(f)·⟨σ, m⟩`
  (the slot of the second section, (6.1.2a)). The other slot ((6.1.2b), changing `σ`) is D3d-2c's
  `reciprocity`: two moving sections of `L_w` differ by a character `χ` of `A₀₁ˣ`; `χ` is not
  identified with `f ↦ f(div m)` on a general `P1Cover`.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne

section General
variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1]

omit [Nontrivial R] in
theorem pairDetComm_self_refl (O L LL : CBun R A0 A1) :
    pairDetComm O L L LL LL (LinearEquiv.refl R _) = LinearEquiv.refl R (pairDet O L L LL) := by
  rw [pairDetComm, Module.Invertible.tensorProductComm_eq_refl, TensorProduct.congr_refl_refl]
  rfl

end General

namespace P1Cover
variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

theorem prComm_self (t : C.A01ˣ) : C.prComm t t = LinearEquiv.refl R (C.pr t t) :=
  pairDetComm_self_refl _ _ _

lemma lamOfEq_trans_lamOfEq {u v : C.A01ˣ} (h : u = v) (h' : v = u) :
    (C.lamOfEq h).trans (C.lamOfEq h') = LinearEquiv.refl R (C.L u).lam := by
  subst h; rfl

theorem prComm_trans_prComm (a t : C.A01ˣ) :
    (C.prComm a t).trans (C.prComm t a) = LinearEquiv.refl R (C.pr a t) := by
  have key : (TensorProduct.congr (C.lamOfEq (mul_comm a t)) (LinearEquiv.refl R (C.L 1).lam)).trans
      (TensorProduct.congr (C.lamOfEq (mul_comm t a)) (LinearEquiv.refl R (C.L 1).lam)) =
      LinearEquiv.refl R _ := by
    rw [← TensorProduct.congr_trans, lamOfEq_trans_lamOfEq, LinearEquiv.refl_trans,
      TensorProduct.congr_refl_refl]
  refine LinearEquiv.ext fun f => TensorProduct.ext' fun x y => ?_
  simp only [prComm, pairDetComm, LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.refl_apply, TensorProduct.comm_symm_tmul]
  exact LinearEquiv.congr_fun key _

section Symbol
variable {C} {w : C.A01ˣ} (σ : C.MovSec w) (t : C.A01ˣ)

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma sec8_one_mul_val : (w : C.A01) = ((1 : C.A01ˣ) : C.A01) * w := by rw [Units.val_one, one_mul]

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma sec8_mul_val_comm : (((w * t : C.A01ˣ)) : C.A01) = t * w := by rw [Units.val_mul, mul_comm]

/-- `⟨L_w, L_t⟩ ≃ N_{D/S}(L_t|_D)` for `D = div σ`, in the chart frames:
`Hom(det 𝒪_D, det 𝒪_D)`. (7.2.1)/(6.1.3) in `C.pr` form. -/
def prDiv : C.pr w t ≃ₗ[R] normLine (R := R) (C.A0 ⧸ Ideal.span {σ.s0}) (C.A0 ⧸ Ideal.span {σ.s0}) σ.d :=
  (pairDetGDiv (C.sDiv 1 w w sec8_one_mul_val σ.hs) (C.sDiv t (w * t) w (sec8_mul_val_comm t) σ.hs)
    (HasRank.of_equiv (C.sV 1 w w σ.hs sec8_one_mul_val).symm σ.hd)
    (HasRank.of_equiv (C.sV t (w * t) w σ.hs (sec8_mul_val_comm t)).symm σ.hd)).trans
  (LinearEquiv.arrowCongr (extE σ.d (C.sV 1 w w σ.hs sec8_one_mul_val))
    (extE σ.d (C.sV t (w * t) w σ.hs (sec8_mul_val_comm t))))

/-- **The symbol `⟨σ, m⟩ ∈ ⟨L_w, L_t⟩`** for a section `m` of `L_t|_D`, `D = div σ`, read in the
chart frame as an element of `𝒪_D = A₀/σ₀`: the preimage of the norm element `N(m)`. -/
def prSymb (m : C.A0 ⧸ Ideal.span {σ.s0}) : C.pr w t :=
  (prDiv σ t).symm (normOf R (C.A0 ⧸ Ideal.span {σ.s0}) σ.d m)

/-- **(8.1.1) for `N = 1`** (= (6.1.2a)): `⟨σ, f m⟩ = f(div σ) ⟨σ, m⟩`, with
`f(div σ) = N_{D/S}(f)` the norm of `f` on `𝒪_D`. -/
theorem prSymb_mul (f m : C.A0 ⧸ Ideal.span {σ.s0}) :
    prSymb σ t (f * m) = Nm σ.hd f • prSymb σ t m := by
  have h := normOf_smul (R := R) (M := C.A0 ⧸ Ideal.span {σ.s0}) σ.hd f m
  rw [smul_eq_mul] at h
  rw [prSymb, prSymb, h, LinearEquiv.map_smul]

lemma normOf_one_eq : normOf R (C.A0 ⧸ Ideal.span {σ.s0}) σ.d (1 : C.A0 ⧸ Ideal.span {σ.s0}) =
    LinearMap.id := by
  have : mulRight R (C.A0 ⧸ Ideal.span {σ.s0}) (1 : C.A0 ⧸ Ideal.span {σ.s0}) = LinearMap.id :=
    LinearMap.ext fun a => by rw [mulRight_apply, smul_eq_mul, mul_one]; rfl
  rw [normOf, this, exteriorPower.map_id]

/-- `⟨σ, 1⟩` is the element of `⟨L_w, L_t⟩` corresponding to `1 ∈ N_{D/S}(𝒪_D)` (6.1.3). -/
theorem prSymb_one : prSymb σ t 1 = (prDiv σ t).symm LinearMap.id := by
  rw [prSymb, normOf_one_eq]

end Symbol

/-- **Deligne's symmetry with a supplied degree sign**: `(−1)^{m n}` times the swap `prComm`,
where `m`, `n` are meant to be `deg L_a`, `deg L_t` (supplied by the caller; `P1Cover` has no
degree function). -/
def prSymm (a t : C.A01ˣ) (m n : ℕ) : C.pr a t ≃ₗ[R] C.pr t a :=
  (C.prComm a t).trans (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (m * n)))

/-- **8.4 / 6.2 for `N = 1`**: on the diagonal, the signed symmetry is `(−1)^n`, `n = deg L`
(since `prComm t t` is the identity, `prComm_self`, and `n² ≡ n mod 2`). -/
theorem prSymm_self (t : C.A01ˣ) (n : ℕ) :
    C.prSymm t t n n = LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ n) := by
  rw [prSymm, prComm_self, LinearEquiv.refl_trans]
  congr 1
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, (h.mul_left n).neg_one_pow]
  · rw [h.neg_one_pow, (h.mul h).neg_one_pow]

end P1Cover
end ArithCoh.Deligne
