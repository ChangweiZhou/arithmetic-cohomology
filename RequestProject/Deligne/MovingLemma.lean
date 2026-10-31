import RequestProject.Deligne.P1Cover
import RequestProject.Deligne.DetFunctor

/-!
# The moving lemma, part 2: biadditivity of `⟨,⟩` for all line bundles (D3c-2)

Setting: D3c-1's curves `X → ℙ¹_R`, finite and locally free (`P1Cover`), over a connected base.

**Results.**
* `flat_of_coker`: `F/φF` is flat if `F` is flat and `φ ⊗ Q` is injective for every `Q`. This
  is a diagram chase on the right-exact rows; no Tor is needed.
* **Regularity after any base change, uniformly over `R`.**
  * `tensor_sep`: `Q ⊗ A₁` is `y`-adically separated.
  * `mT_one_add_y_injective`, `…01`: `1 + y c` is regular on `Q ⊗ A₁` and on `Q ⊗ A₀₁`.
  * `mT_ypow_injective`: the same for `yⁿ` on `Q ⊗ A₁`.
  * Hence `A₀/s₀` (`flat_quot_s0`) and `A₁/yⁿ` (`flat_quot_ypow`) are flat over `R`.
* `hb_gen`, `fp_fin_proj`, `secDiv_V_fp`: the fibre-product models with a bounded window are
  finite projective, so `Γ(D, ·)` is finitely presented (`GDiv.m_ses`).
* `secV0`, `secV1`, `sDiv_hinj`: `Γ(D, L|_D) ≅ A₀/s₀`, since `D = div(s)` misses `E`, and
  `Γ(nE, L|_{nE}) ≅ A₁/yⁿ`.
* `eRank`, `dRank`: these modules are finite projective of one constant rank for every bundle.
* **`biaddOfSection`, `biadd`**: `⟨L_a ⊗ L_b, L_t⟩ ≅ ⟨L_a, L_t⟩ ⊗ ⟨L_b, L_t⟩` for **all**
  chart-trivial line bundles. It feeds the presentation `L_t ≅ 𝒪(div s − nE)` into D3b-2's
  `pairDetBiadd`.
  * The restriction isomorphisms on `nE` and on `D` are the chart-frame identifications
    `Γ ≅ A₁/yⁿ` and `Γ ≅ A₀/s₀` (`eSwap`, `sSwap`).
  * With `pairDetComm` the same holds in the other slot.
-/

noncomputable section

open Polynomial LaurentPolynomial Module Matrix TensorProduct

set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.Deligne

/-! ### Flatness of a cokernel -/

section FlatCoker

variable {R : Type u} [CommRing R] {F M : Type u} [AddCommGroup F] [Module R F] [Module.Flat R F]
  [AddCommGroup M] [Module R M]

/-- **A cokernel `F/φF` is flat** if `F` is flat and `φ` stays injective after every base change
`Q ⊗ −` (i.e. `Tor₁(F/φF, Q) = 0`). Diagram chase on the right-exact rows. -/
theorem flat_of_coker (φ : F →ₗ[R] F) (π : F →ₗ[R] M) (hπ : Function.Surjective π)
    (hex : Function.Exact φ π)
    (hφ : ∀ (Q : Type u) [AddCommGroup Q] [Module R Q], Function.Injective (φ.lTensor Q)) :
    Module.Flat R M := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ f hf
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have comm : ∀ {A B C D : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] (f : A →ₗ[R] B)
      (g : C →ₗ[R] D) (z : A ⊗[R] C), g.lTensor B (f.rTensor C z) = f.rTensor D (g.lTensor A z) :=
    fun f g z => by
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
        LinearMap.comp_apply]
  obtain ⟨a, rfl⟩ := LinearMap.lTensor_surjective N hπ x
  have h1 : π.lTensor N' (f.rTensor F a) = 0 := by rw [comm]; exact hx
  obtain ⟨b, hb⟩ := (_root_.lTensor_exact N' hex hπ _).mp h1
  set q := (LinearMap.range f).mkQ
  have h2 : φ.lTensor (N' ⧸ LinearMap.range f) (q.rTensor F b) = 0 := by
    rw [comm, hb, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show q ∘ₗ f = 0 from LinearMap.ext fun n => (Submodule.Quotient.mk_eq_zero _).mpr ⟨n, rfl⟩,
      LinearMap.rTensor_zero, LinearMap.zero_apply]
  have h3 : q.rTensor F b = 0 := hφ _ (h2.trans (map_zero _).symm)
  obtain ⟨b', hb'⟩ := (_root_.rTensor_exact F (LinearMap.exact_map_mkQ_range f)
    (Submodule.mkQ_surjective _) b).mp h3
  have h4 : f.rTensor F (a - φ.lTensor N b') = 0 := by
    rw [map_sub, ← comm, hb', hb, sub_self]
  have h5 : a = φ.lTensor N b' := sub_eq_zero.mp
    (Module.Flat.rTensor_preserves_injective_linearMap f hf (h4.trans (map_zero _).symm))
  rw [h5]
  exact (_root_.lTensor_exact N hex hπ _).mpr ⟨b', rfl⟩

end FlatCoker


/-! ### Regularity after any base change -/

section Tensor

variable {R : Type u} [CommRing R]

/-- Multiplication by `a` on `Q ⊗ A`. -/
abbrev mT (R : Type u) [CommRing R] (Q : Type u) [AddCommGroup Q] [Module R Q] {A : Type u}
    [CommRing A] [Algebra R A]
    (a : A) : Q ⊗[R] A →ₗ[R] Q ⊗[R] A :=
  (LinearMap.mulLeft R a).lTensor Q

variable {Q : Type u} [AddCommGroup Q] [Module R Q] {A B : Type u} [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B]

lemma mT_mul (a b : A) (z : Q ⊗[R] A) : mT R Q (a * b) z = mT R Q a (mT R Q b z) := by
  rw [mT, LinearMap.mulLeft_mul, LinearMap.lTensor_comp, LinearMap.comp_apply]

lemma mT_one (z : Q ⊗[R] A) : mT R Q (1 : A) z = z := by
  rw [mT, LinearMap.mulLeft_one, LinearMap.lTensor_id, LinearMap.id_apply]

lemma mT_add (a b : A) (z : Q ⊗[R] A) : mT R Q (a + b) z = mT R Q a z + mT R Q b z := by
  rw [mT, show LinearMap.mulLeft R (a + b) = LinearMap.mulLeft R a + LinearMap.mulLeft R b from
    LinearMap.ext fun x => add_mul a b x, LinearMap.lTensor_add, LinearMap.add_apply]

lemma mT_neg (a : A) (z : Q ⊗[R] A) : mT R Q (-a) z = -mT R Q a z := by
  rw [mT, show LinearMap.mulLeft R (-a) = -LinearMap.mulLeft R a from
    LinearMap.ext fun x => neg_mul a x, LinearMap.lTensor_neg, LinearMap.neg_apply]

lemma mT_injective_of_isUnit (a : Aˣ) : Function.Injective (mT R Q (a : A)) := fun x y h => by
  have := congrArg (mT R Q (↑a⁻¹ : A)) h
  rwa [← mT_mul, ← mT_mul, Units.inv_mul, mT_one, mT_one] at this

/-- Intertwining: if `f (a x) = b f(x)` then `f ⊗ Q` intertwines `a` and `b`. -/
lemma lT_comm (f : A →ₗ[R] B) (a : A) (b : B) (h : ∀ x, f (a * x) = b * f x) (z : Q ⊗[R] A) :
    f.lTensor Q (mT R Q a z) = mT R Q b (f.lTensor Q z) := by
  rw [mT, mT, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← LinearMap.lTensor_comp]
  congr 2
  exact LinearMap.ext h

lemma lTensor_inj_of_retr {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (i : M →ₗ[R] N) (r : N →ₗ[R] M) (h : ∀ a, r (i a) = a) :
    Function.Injective (i.lTensor Q) := fun x y hxy => by
  have := congrArg (r.lTensor Q) hxy
  rwa [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp, show r ∘ₗ i = LinearMap.id from LinearMap.ext h,
    LinearMap.lTensor_id, LinearMap.id_apply, LinearMap.id_apply] at this

end Tensor

/-- Truncation `R[x^±] → R[x]`, `R`-linearly. -/
def truncL {R : Type u} [CommRing R] : R[T;T⁻¹] →ₗ[R] R[X] where
  toFun := trunc
  map_add' := map_add trunc
  map_smul' r f := by ext k; simp [trunc_coeff]

lemma truncL_toLaurent {R : Type u} [CommRing R] (p : R[X]) : truncL (toLaurent p) = p := by
  ext k; simp [truncL, trunc_coeff, toL_apply]

/-- Truncation in degrees `< K`. -/
def polyTrunc {R : Type u} [CommRing R] (K : ℕ) : R[X] →ₗ[R] R[X] :=
  ∑ k ∈ Finset.range K, (Polynomial.monomial k) ∘ₗ (Polynomial.lcoeff R k)

lemma polyTrunc_X_pow_mul {R : Type u} [CommRing R] (K : ℕ) (p : R[X]) :
    polyTrunc K (X ^ K * p) = 0 := by
  simp only [polyTrunc, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    Polynomial.lcoeff_apply, coeff_X_pow_mul']
  exact Finset.sum_eq_zero fun k hk => by
    rw [if_neg (by simp at hk; omega), map_zero]

lemma polyTrunc_eq {R : Type u} [CommRing R] (p : R[X]) (K : ℕ) (h : p.natDegree < K) :
    polyTrunc K p = p := by
  simp only [polyTrunc, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    Polynomial.lcoeff_apply]
  exact (as_sum_range' p K h).symm

/-- `divX`, `R`-linearly. -/
def divXL {R : Type u} [CommRing R] : R[X] →ₗ[R] R[X] where
  toFun := Polynomial.divX
  map_add' _ _ := Polynomial.divX_add
  map_smul' r p := by ext k; simp [Polynomial.coeff_divX]

lemma divXL_X_mul {R : Type u} [CommRing R] (p : R[X]) : divXL (X * p) = p := by
  ext k; simp [divXL, Polynomial.coeff_divX, coeff_X_mul]

namespace P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R)

/-- A retraction of `ρ₀`. -/
def retr0 : C.A01 →ₗ[R] C.A0 :=
  C.e0.symm.toLinearMap ∘ₗ LinearMap.pi (fun i => truncL ∘ₗ LinearMap.proj i) ∘ₗ
    C.e01.toLinearMap

lemma retr0_ρ0 (a : C.A0) : C.retr0 (C.ρ0 a) = a := by
  apply C.e0.injective
  simp only [retr0, LinearMap.comp_apply, LinearEquiv.coe_coe, C.hr0, LinearEquiv.apply_symm_apply]
  funext i
  simp [iA_apply, truncL_toLaurent]

/-- A retraction of `ρ₁`. -/
def retr1 : C.A01 →ₗ[R] C.A1 :=
  C.e1.symm.toLinearMap ∘ₗ LinearMap.pi (fun i => truncL ∘ₗ
    (LaurentPolynomial.invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toLinearMap ∘ₗ LinearMap.proj i) ∘ₗ
    mv C.g' ∘ₗ C.e01.toLinearMap

lemma retr1_ρ1 (c : C.A1) : C.retr1 (C.ρ1 c) = c := by
  apply C.e1.injective
  simp only [retr1, LinearMap.comp_apply, LinearEquiv.coe_coe, C.hr1, LinearEquiv.apply_symm_apply,
    rB_apply, mv_apply, mulVec_mulVec, C.hg'g, one_mulVec]
  funext i
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, iI_apply,
    AlgEquiv.toLinearMap_apply]
  erw [involutive_invert]
  exact truncL_toLaurent _

/-- Truncation of `A₁` in `y`-degrees `< K`. -/
def PK (K : ℕ) : C.A1 →ₗ[R] C.A1 :=
  C.e1.symm.toLinearMap ∘ₗ LinearMap.pi (fun i => polyTrunc K ∘ₗ LinearMap.proj i) ∘ₗ
    C.e1.toLinearMap

lemma PK_comp_y (K : ℕ) : C.PK K ∘ₗ LinearMap.mulLeft R (C.y1 ^ K) = 0 := LinearMap.ext fun b => by
  apply C.e1.injective
  simp only [PK, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulLeft_apply, he1_pow,
    LinearEquiv.apply_symm_apply, LinearMap.zero_apply, map_zero]
  funext i
  simp [polyTrunc_X_pow_mul]

lemma PK_eventually (b : C.A1) : ∃ K0, ∀ K, K0 ≤ K → C.PK K b = b := by
  refine ⟨∑ i, (C.e1 b i).natDegree + 1, fun K hK => C.e1.injective ?_⟩
  simp only [PK, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  funext i
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine polyTrunc_eq _ _ ?_
  have : (C.e1 b i).natDegree ≤ ∑ j, (C.e1 b j).natDegree :=
    Finset.single_le_sum (f := fun j => (C.e1 b j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

variable {Q : Type u} [AddCommGroup Q] [Module R Q]

lemma PK_tensor_eventually (z : Q ⊗[R] C.A1) :
    ∃ K0, ∀ K, K0 ≤ K → (C.PK K).lTensor Q z = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ => map_zero _⟩
  | tmul q b =>
    obtain ⟨K0, h⟩ := C.PK_eventually b
    exact ⟨K0, fun K hK => by rw [LinearMap.lTensor_tmul, h K hK]⟩
  | add x y hx hy =>
    obtain ⟨K1, h1⟩ := hx
    obtain ⟨K2, h2⟩ := hy
    exact ⟨max K1 K2, fun K hK => by
      rw [map_add, h1 K (le_of_max_le_left hK), h2 K (le_of_max_le_right hK)]⟩

/-- **`Q ⊗ A₁` is `y`-adically separated**, for every `R`-module `Q`. -/
lemma tensor_sep (z : Q ⊗[R] C.A1) (h : ∀ m, ∃ z', z = mT R Q (C.y1 ^ m) z') : z = 0 := by
  obtain ⟨K, hK⟩ := C.PK_tensor_eventually z
  obtain ⟨z', hz'⟩ := h K
  rw [← hK K le_rfl, hz', mT, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, PK_comp_y,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- **`1 + y c` stays regular on `Q ⊗ A₁`** for every `R`-module `Q`. Uniform: no fibres. -/
lemma mT_one_add_y_injective (c : C.A1) : Function.Injective (mT R Q (1 + C.y1 * c)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => C.tensor_sep z fun m => ?_
  have h1 : mT R Q (-(C.y1 * c)) z = z := by
    rw [mT_add, mT_one] at hz
    rw [mT_neg, eq_neg_of_add_eq_zero_right hz, neg_neg]
  refine ⟨mT R Q ((-c) ^ m) z, ?_⟩
  rw [← mT_mul]
  induction m with
  | zero => simp [mT_one]
  | succ k ih =>
    calc z = mT R Q (C.y1 ^ k * (-c) ^ k) z := ih
      _ = mT R Q (C.y1 ^ k * (-c) ^ k) (mT R Q (-(C.y1 * c)) z) := by rw [h1]
      _ = mT R Q (C.y1 ^ k * (-c) ^ k * -(C.y1 * c)) z := (mT_mul _ _ _).symm
      _ = _ := by rw [show C.y1 ^ k * (-c) ^ k * -(C.y1 * c) = C.y1 ^ (k + 1) * (-c) ^ (k + 1) by
            ring]

/-- `y` as a unit of the overlap. -/
lemma mT_xpow_injective (K : ℕ) : Function.Injective (mT R Q (C.ρ0 C.x0 ^ K)) := by
  have h : ((C.xU ^ K : C.A01ˣ) : C.A01) = C.ρ0 C.x0 ^ K := by
    rw [Units.val_pow_eq_pow_val]; rfl
  rw [← h]
  exact mT_injective_of_isUnit (R := R) (Q := Q) (C.xU ^ K)

/-- **`Q ⊗ A₀₁ = (Q ⊗ A₁)[1/y]`.** -/
lemma tensor_xpow (z : Q ⊗[R] C.A01) :
    ∃ K0, ∀ K, K0 ≤ K → ∃ z1, z = mT R Q (C.ρ0 C.x0 ^ K) (C.ρ1.toLinearMap.lTensor Q z1) := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, fun K _ => ⟨0, by simp⟩⟩
  | tmul q a =>
    obtain ⟨k, b, rfl⟩ := C.exists_xpow_mul a
    refine ⟨k, fun K hK => ⟨q ⊗ₜ (C.y1 ^ (K - k) * b), ?_⟩⟩
    simp only [mT, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    congr 1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [Nat.add_sub_cancel_left, map_mul, map_pow, pow_add, mul_assoc, ← mul_assoc (_ ^ j),
      ← mul_pow, C.hxy, one_pow, one_mul]
  | add x y hx hy =>
    obtain ⟨K1, h1⟩ := hx
    obtain ⟨K2, h2⟩ := hy
    refine ⟨max K1 K2, fun K hK => ?_⟩
    obtain ⟨z1, hz1⟩ := h1 K (le_of_max_le_left hK)
    obtain ⟨z2, hz2⟩ := h2 K (le_of_max_le_right hK)
    exact ⟨z1 + z2, by rw [hz1, hz2, map_add, map_add]⟩

/-- **`ρ₁(1 + y c)` stays regular on `Q ⊗ A₀₁`.** -/
lemma mT_one_add_y_injective01 (c : C.A1) :
    Function.Injective (mT R Q (C.ρ1 (1 + C.y1 * c))) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨K, hK⟩ := C.tensor_xpow z
  obtain ⟨z1, hz1⟩ := hK K le_rfl
  have hc : ∀ x, C.ρ1.toLinearMap ((1 + C.y1 * c) * x) = C.ρ1 (1 + C.y1 * c) * C.ρ1.toLinearMap x :=
    fun x => by rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul]
  have h1 : C.ρ1.toLinearMap.lTensor Q (mT R Q (1 + C.y1 * c) z1) = 0 := by
    apply C.mT_xpow_injective K
    rw [map_zero, lT_comm C.ρ1.toLinearMap _ _ hc, ← mT_mul, mul_comm (C.ρ0 C.x0 ^ K), mT_mul,
      ← hz1, hz]
  have h2 := lTensor_inj_of_retr (Q := Q) C.ρ1.toLinearMap C.retr1 (fun c => C.retr1_ρ1 c)
    (h1.trans (map_zero _).symm)
  rw [hz1, C.mT_one_add_y_injective c (h2.trans (map_zero _).symm), map_zero, map_zero]

/-- `yⁿ` stays regular on `Q ⊗ A₁` (it has an `R`-linear left inverse). -/
def divY : C.A1 →ₗ[R] C.A1 :=
  C.e1.symm.toLinearMap ∘ₗ LinearMap.pi (fun i => divXL ∘ₗ LinearMap.proj i) ∘ₗ C.e1.toLinearMap

lemma divY_y (b : C.A1) : C.divY (C.y1 * b) = b := by
  apply C.e1.injective
  simp only [divY, LinearMap.comp_apply, LinearEquiv.coe_coe, C.he1, LinearEquiv.apply_symm_apply]
  funext i
  simp [divXL_X_mul]

lemma divY_pow_ypow (n : ℕ) (b : C.A1) : (C.divY ^ n) (C.y1 ^ n * b) = b := by
  induction n generalizing b with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ, mul_assoc, ih, divY_y]

lemma mT_ypow_injective (n : ℕ) : Function.Injective (mT R Q (C.y1 ^ n)) :=
  lTensor_inj_of_retr (Q := Q) (LinearMap.mulLeft R (C.y1 ^ n)) (C.divY ^ n)
    (fun b => C.divY_pow_ypow n b)

end P1Cover


/-! ### Degree bounds for an arbitrary bounded window -/

section HbGen

variable {R : Type u} [CommRing R] {r : ℕ} {h h' : Matrix (Fin r) (Fin r) R[T;T⁻¹]}
  (hh'h : h' * h = 1) {N W : ℕ} (hN : ∀ i j n, (N : ℤ) < |n| → h i j n = 0)
  (hN' : ∀ i j n, (N : ℤ) < |n| → h' i j n = 0)

include hh'h hN hN' in
/-- **Degree bounds for the fibre-product model with a bounded window** (generalizing D4d-1's
`win_hb`): if `iA a = rB h c − F` with `F` supported in degrees `[−W, W]`, then
`a, c ∈ box (N + W)`. -/
theorem hb_gen {a c : Fin r → R[X]} {F : Lam R r} (hF : ∀ i n, (W : ℤ) < |n| → F i n = 0)
    (hA : iA R r a = rB h c - F) :
    a ∈ box (R := R) (r := r) (N + W) ∧ c ∈ box (R := R) (r := r) (N + W) := by
  have hI : ∀ i n, 0 < n → iI R r c i n = 0 := fun i n hn => by
    rw [iI_apply, invert_apply, toL_apply, if_neg (by omega)]
  have hB : ∀ i n, (N : ℤ) < n → rB h c i n = 0 := fun i n hn =>
    mulVec_apply_ub h _ N 0 (fun i j n hn => hN i j n (by rw [abs_of_pos (by omega)]; omega))
      (fun j n hn => hI j n hn) i n (by omega)
  refine ⟨mem_box _ a fun i k hk => ?_, mem_box _ c fun i k hk => ?_⟩
  · have h1 := congrArg (fun p : Lam R r => p i (k : ℤ)) hA
    simp only [iA_apply, toL_apply, Nat.cast_nonneg, if_true, Int.toNat_natCast, Pi.sub_apply] at h1
    rw [h1, Finsupp.sub_apply, hB i _ (by omega), hF i _ (by rw [abs_of_nonneg (by omega)]; omega),
      sub_zero]
  · have hc : iI R r c = h' *ᵥ (F + iA R r a) := by
      rw [hA, add_sub_cancel, rB_apply, mulVec_mulVec, hh'h, one_mulVec]
    have h1 := congrArg (fun v : Lam R r => v i (-(k : ℤ))) hc
    simp only [iI_apply, invert_apply, neg_neg, toL_apply, Nat.cast_nonneg, if_true,
      Int.toNat_natCast] at h1
    rw [h1]
    refine mulVec_apply_lb h' _ (-(N : ℤ)) (-(W : ℤ))
      (fun i j n hn => hN' i j n (by rw [abs_of_neg (by omega)]; omega)) (fun j n hn => ?_) i _
      (by omega)
    rw [Pi.add_apply, Finsupp.add_apply, hF j n (by rw [abs_of_neg (by omega)]; omega), iA_apply,
      toL_apply, if_neg (by omega), add_zero]

end HbGen

namespace P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R)

instance : Module.Projective R C.A01 := Module.Projective.of_equiv C.e01.symm
instance : Module.Flat R C.A0 := Module.Flat.of_linearEquiv C.e0
instance : Module.Flat R C.A1 := Module.Flat.of_linearEquiv C.e1

variable [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

/-- **Fibre-product models of `L_v` with any bounded window are finite projective.** -/
theorem fp_fin_proj (v : C.A01ˣ) {k : ℕ} (f : (Fin k → R) →ₗ[R] C.A01) {W : ℕ}
    (hW : ∀ y i n, (W : ℤ) < |n| → C.e01 (f y) i n = 0)
    (hf : ∀ z, ∃ y c, z = f y - cech2 (C.L v).r0 (C.L v).r1 c) :
    Module.Finite R (fpP0 (cech2 (C.L v).r0 (C.L v).r1) f) ∧
      Module.Projective R (fpP0 (cech2 (C.L v).r0 (C.L v).r1) f) := by
  set N := bundleN (C.bm v) (C.bm' v)
  let M0f := (box (R := R) (r := C.d) (N + W)).map C.e0.symm.toLinearMap
  let M1f := (box (R := R) (r := C.d) (N + W)).map C.e1.symm.toLinearMap
  haveI : Module.Finite R M0f := Module.Finite.equiv (C.e0.symm.submoduleMap _)
  haveI : Module.Projective R M0f := Module.Projective.of_equiv (C.e0.symm.submoduleMap _)
  haveI : Module.Finite R M1f := Module.Finite.equiv (C.e1.symm.submoduleMap _)
  haveI : Module.Projective R M1f := Module.Projective.of_equiv (C.e1.symm.submoduleMap _)
  have hb : ∀ x ∈ fpP0 (cech2 (C.L v).r0 (C.L v).r1) f, x.2.1 ∈ M0f ∧ x.2.2 ∈ M1f := by
    rintro ⟨y, a, c⟩ hx
    simp only [fpP0, LinearMap.mem_ker, coneOut_apply, L_cech, sub_eq_zero] at hx
    have hA : iA R C.d (C.e0 a) = rB (C.bm v) (C.e1 c) - C.e01 (f y) := by
      rw [hx]
      simp only [cech2_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, map_sub, C.bm_spec, C.hr0, sub_sub_cancel]
    obtain ⟨h0, h1⟩ := hb_gen (C.bm'_mul_bm v) (bundleN_g _ _) (bundleN_g' _ _) (hW y) hA
    exact ⟨(Submodule.mem_map_equiv _).mpr (by simpa using h0),
      (Submodule.mem_map_equiv _).mpr (by simpa using h1)⟩
  exact ⟨fp_finite_of_box _ _ f hf M0f M1f hb, fp_projective_of_box _ _ f hf M0f M1f hb⟩

end P1Cover


/-! ### `Γ(D, ·)` for the divisor steps: finite presentation, the isomorphisms, flatness -/

namespace P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

section SecV

variable (u v w : C.A01ˣ) (hv : (v : C.A01) = u * w) {s0 : C.A0} {s1 : C.A1}
  (hs : C.ρ0 s0 = ↑w * C.ρ1 s1)
  (hσ : ∀ z, C.ρ0 s0 * z = 0 → z = 0) (hsurj : ∀ z, ∃ c q, z = C.ρ1 c + C.ρ0 s0 * q)

/-- The window `f` of a section step has bounded degrees. -/
theorem secDiv_hW : ∃ W : ℕ, ∀ y i n, (W : ℤ) < |n| →
    C.e01 ((C.secDiv u v w hv hs hσ hsurj).f y) i n = 0 := by
  obtain ⟨S, hS⟩ := exists_matrix_bound (C.mulMat (C.ρ0 s0))
  set N := bundleN (C.bm u) (C.bm' u)
  refine ⟨S + N, fun y i n hn => ?_⟩
  have he : C.e01 ((C.secDiv u v w hv hs hσ hsurj).f y) = C.mulMat (C.ρ0 s0) *ᵥ fW N y := by
    rw [mulMat_mulVec]; rfl
  rw [he]
  rcases lt_or_gt_of_ne (show n ≠ 0 by rintro rfl; simp at hn; omega) with hn0 | hn0
  · refine mulVec_apply_lb _ _ (-(S : ℤ)) (-(N : ℤ))
      (fun i j n hn => hS i j n (by rw [abs_of_neg (by omega)]; omega))
      (fun j n hn => fW_coeff_zero N y j n (Or.inr hn)) i n ?_
    rw [abs_of_neg hn0] at hn; omega
  · refine mulVec_apply_ub _ _ (S : ℤ) 0
      (fun i j n hn => hS i j n (by rw [abs_of_pos (by omega)]; omega))
      (fun j n hn => fW_coeff_zero N y j n (Or.inl (by omega))) i n ?_
    rw [abs_of_pos hn0] at hn; omega

/-- **`Γ(D, ·)` is finitely presented**: it is the cokernel of the map of finite projective
fibre-product models `P' → P` (`GDiv.m_ses`). -/
theorem secDiv_V_fp : Module.FinitePresentation R (C.secDiv u v w hv hs hσ hsurj).V := by
  obtain ⟨W, hW⟩ := C.secDiv_hW u v w hv hs hσ hsurj
  obtain ⟨h1, h2⟩ := C.fp_fin_proj v (C.secDiv u v w hv hs hσ hsurj).f hW
    (C.secDiv u v w hv hs hσ hsurj).hf
  haveI := Module.finitePresentation_of_projective R
    (fpP0 (cech2 (C.L v).r0 (C.L v).r1) (C.secDiv u v w hv hs hσ hsurj).f)
  have hses := (C.secDiv u v w hv hs hσ hsurj).m_ses
  haveI : Module.Finite R (C.L u).P0 := (C.L u).fP0
  haveI : Module.Finite R (fpP0 (cech2 (C.L u).r0 (C.L u).r1) (C.L u).u1) :=
    Module.Finite.equiv (fpEquiv (C.L u).model)
  refine Module.finitePresentation_of_surjective _ hses.surj ?_
  rw [hses.exact.linearMap_ker_eq, LinearMap.range_eq_map]
  exact (Module.Finite.fg_top).map _

/-- **`Γ(D, L_v|_D) ≅ A₀/s₀`** (first projection) when `D` misses `E`, i.e. `A₁/s₁ ≅ A₀₁/s`. -/
def secV0 (hinj : ∀ c q, (v : C.A01) * C.ρ1 c = C.ρ0 s0 * q → c ∈ Ideal.span {s1}) :
    (C.secDiv u v w hv hs hσ hsurj).V ≃ₗ[R] (C.A0 ⧸ Ideal.span {s0}) :=
  LinearEquiv.ofBijective (LinearMap.fst R _ _ ∘ₗ (C.secDiv u v w hv hs hσ hsurj).V.subtype) ⟨by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨⟨α, β⟩, hmem⟩ := x
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.fst_apply] at hx
    subst hx
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective β
    have h := LinearMap.mem_ker.mp hmem
    simp only [secDiv, dKs, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.fst_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_zero, sub_zero,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
    obtain ⟨q, hq⟩ := h
    have hc := hinj c q (by rw [← hq, mul_comm])
    exact Subtype.ext (Prod.ext rfl (Ideal.Quotient.eq_zero_iff_mem.mpr hc)), fun α => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective α
    obtain ⟨c, q, hcq⟩ := hsurj (↑v⁻¹ * C.ρ0 a)
    refine ⟨⟨(Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ c), LinearMap.mem_ker.mpr ?_⟩, rfl⟩
    simp only [secDiv, dKs, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.fst_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, ← map_mul, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    refine ⟨-(↑v * q), ?_⟩
    have hvi : (v : C.A01) * ↑v⁻¹ = 1 := Units.mul_inv v
    have := congrArg (fun z => (v : C.A01) * z) hcq
    simp only at this
    linear_combination this - C.ρ0 a * hvi⟩

/-- **`Γ(nE, L_v|_{nE}) ≅ A₁/s₁`** (second projection) for `s₀ = 1`. -/
def secV1 (h0 : s0 = 1) :
    (C.secDiv u v w hv hs hσ hsurj).V ≃ₗ[R] (C.A1 ⧸ Ideal.span {s1}) :=
  haveI : Subsingleton (C.A0 ⧸ Ideal.span {s0}) :=
    Ideal.Quotient.subsingleton_iff.mpr (by rw [h0, Ideal.span_singleton_one])
  haveI : Subsingleton (C.A01 ⧸ Ideal.span {C.ρ0 s0}) :=
    Ideal.Quotient.subsingleton_iff.mpr (by rw [h0, map_one, Ideal.span_singleton_one])
  LinearEquiv.ofBijective (LinearMap.snd R _ _ ∘ₗ (C.secDiv u v w hv hs hσ hsurj).V.subtype) ⟨by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨⟨α, β⟩, hmem⟩ := x
    simp only [LinearMap.comp_apply, LinearMap.snd_apply] at hx
    exact Subtype.ext (Prod.ext (Subsingleton.elim (α := C.A0 ⧸ Ideal.span {s0}) _ _) hx),
    fun β => ⟨⟨(0, β), LinearMap.mem_ker.mpr
      (Subsingleton.elim (α := C.A01 ⧸ Ideal.span {C.ρ0 s0}) _ _)⟩, rfl⟩⟩

end SecV

/-- **`A₀/s₀` is flat over `R`** for the moving section: `s₀` stays regular on `Q ⊗ A₀` for every
`Q`, because `ρ₀ s₀ = w · ρ₁(1 + y c)` does on `Q ⊗ A₀₁` (`mT_one_add_y_injective01`). -/
theorem flat_quot_s0 (w : C.A01ˣ) {s0 : C.A0} {c : C.A1}
    (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c)) : Module.Flat R (C.A0 ⧸ Ideal.span {s0}) := by
  refine flat_of_coker (LinearMap.mulLeft R s0) (Ideal.Quotient.mkₐ R _).toLinearMap
    (Ideal.Quotient.mkₐ_surjective R _) (fun y => ?_) (fun Q _ _ => ?_)
  · simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton', Set.mem_range, LinearMap.mulLeft_apply]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, by rw [← ha, mul_comm]⟩, fun ⟨a, ha⟩ => ⟨a, by rw [← ha, mul_comm]⟩⟩
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    have h1 : mT R Q (C.ρ0 s0) (C.ρ0.toLinearMap.lTensor Q z) = 0 := by
      rw [← lT_comm C.ρ0.toLinearMap s0 (C.ρ0 s0) (fun x => by
        rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul])]
      exact (congrArg _ hz).trans (map_zero _)
    rw [hs, mT_mul] at h1
    have h2 := mT_injective_of_isUnit (R := R) (Q := Q) w (h1.trans (map_zero _).symm)
    have h3 := C.mT_one_add_y_injective01 c (h2.trans (map_zero _).symm)
    exact lTensor_inj_of_retr (Q := Q) C.ρ0.toLinearMap C.retr0 (fun a => C.retr0_ρ0 a)
      (h3.trans (map_zero _).symm)

/-- **`A₁/yⁿ` is flat over `R`.** -/
theorem flat_quot_ypow (n : ℕ) : Module.Flat R (C.A1 ⧸ Ideal.span {C.y1 ^ n}) := by
  refine flat_of_coker (LinearMap.mulLeft R (C.y1 ^ n)) (Ideal.Quotient.mkₐ R _).toLinearMap
    (Ideal.Quotient.mkₐ_surjective R _) (fun y => ?_) (fun Q _ _ => C.mT_ypow_injective n)
  simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton', Set.mem_range, LinearMap.mulLeft_apply]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, by rw [← ha, mul_comm]⟩, fun ⟨a, ha⟩ => ⟨a, by rw [← ha, mul_comm]⟩⟩

/-- `D = div(s)` misses `E`: `A₁/(1 + y c) → A₀₁/(s)` is injective. -/
theorem sDiv_hinj (v w : C.A01ˣ) {s0 : C.A0} {c : C.A1}
    (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c)) (c' : C.A1) (q : C.A01)
    (h : (v : C.A01) * C.ρ1 c' = C.ρ0 s0 * q) : c' ∈ Ideal.span {1 + C.y1 * c} := by
  obtain ⟨k, b, hb⟩ := C.exists_xpow_mul (↑v⁻¹ * ↑w * q)
  have hvi : (↑v⁻¹ : C.A01) * ↑v = 1 := Units.inv_mul v
  have h1 : C.ρ1 c' = C.ρ1 (1 + C.y1 * c) * (C.ρ0 C.x0 ^ k * C.ρ1 b) := by
    rw [← hb]; rw [hs] at h; linear_combination (↑v⁻¹ : C.A01) * h - C.ρ1 c' * hvi
  have hk : C.ρ1 C.y1 ^ k * C.ρ0 C.x0 ^ k = 1 := by rw [← mul_pow, C.hyx, one_pow]
  have h2 : C.y1 ^ k * c' = (1 + C.y1 * c) * b := by
    apply C.ρ1_injective
    rw [map_mul, map_mul (C.ρ1) (1 + C.y1 * c), map_pow, h1]
    linear_combination (C.ρ1 (1 + C.y1 * c) * C.ρ1 b) * hk
  obtain ⟨e, he⟩ := sub_dvd_pow_sub_pow (1 : C.A1) (-(C.y1 * c)) k
  rw [show (1 : C.A1) - -(C.y1 * c) = 1 + C.y1 * c by ring, one_pow] at he
  refine Ideal.mem_span_singleton'.mpr ⟨e * c' + (-c) ^ k * b, ?_⟩
  linear_combination (-c') * he - (-c) ^ k * h2

end P1Cover


/-! ### The two families of steps: `Γ` is finite projective of constant rank -/

namespace P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

section Steps

variable (u v : C.A01ˣ)

/-- `Γ(nE, L_v|_{nE}) ≅ A₁/yⁿ` for the step along `nE`. -/
def eV (n : ℕ) (hv : (v : C.A01) = u * ↑(C.xU ^ n)) :
    (C.eDiv u v n hv).V ≃ₗ[R] (C.A1 ⧸ Ideal.span {C.y1 ^ n}) :=
  C.secV1 u v (C.xU ^ n) hv _ _ _ rfl

instance (n : ℕ) (hv : (v : C.A01) = u * ↑(C.xU ^ n)) :
    Module.FinitePresentation R (C.eDiv u v n hv).V :=
  C.secDiv_V_fp u v (C.xU ^ n) hv _ _ _

instance (n : ℕ) (hv : (v : C.A01) = u * ↑(C.xU ^ n)) : Module.Flat R (C.eDiv u v n hv).V :=
  haveI := C.flat_quot_ypow n
  Module.Flat.of_linearEquiv (C.eV u v n hv)

instance (n : ℕ) (hv : (v : C.A01) = u * ↑(C.xU ^ n)) :
    Module.Projective R (C.eDiv u v n hv).V :=
  Module.Flat.projective_of_finitePresentation

variable (w : C.A01ˣ) {s0 : C.A0} {c : C.A1} (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c))

/-- `Γ(D, L_v|_D) ≅ A₀/s₀` for the step along `D = div(s)`: `D` misses `E`. -/
def sV (hv : (v : C.A01) = u * w) : (C.sDiv u v w hv hs).V ≃ₗ[R] (C.A0 ⧸ Ideal.span {s0}) :=
  C.secV0 u v w hv hs _ _ (fun c' q h => C.sDiv_hinj v w hs c' q h)

instance (hv : (v : C.A01) = u * w) : Module.FinitePresentation R (C.sDiv u v w hv hs).V :=
  C.secDiv_V_fp u v w hv hs _ _

instance (hv : (v : C.A01) = u * w) : Module.Flat R (C.sDiv u v w hv hs).V :=
  haveI := C.flat_quot_s0 w hs
  Module.Flat.of_linearEquiv (C.sV u v w hs hv)

instance (hv : (v : C.A01) = u * w) : Module.Projective R (C.sDiv u v w hv hs).V :=
  Module.Flat.projective_of_finitePresentation

end Steps

/-- **The steps along `nE` have one constant rank** (`= nd`; only constancy is used). -/
theorem eRank (n : ℕ) : ∃ e, ∀ (u v : C.A01ˣ) (hv : (v : C.A01) = u * ↑(C.xU ^ n)),
    HasRank (R := R) (C.eDiv u v n hv).V e := by
  have h1 : ((C.xU ^ n : C.A01ˣ) : C.A01) = ((1 : C.A01ˣ) : C.A01) * ↑(C.xU ^ n) := by
    rw [Units.val_one, one_mul]
  haveI : Module.FinitePresentation R (C.A1 ⧸ Ideal.span {C.y1 ^ n}) :=
    Module.FinitePresentation.of_equiv (C.eV 1 (C.xU ^ n) n h1)
  haveI := C.flat_quot_ypow n
  haveI : Module.Projective R (C.A1 ⧸ Ideal.span {C.y1 ^ n}) :=
    Module.Flat.projective_of_finitePresentation (R := R)
  obtain ⟨e, he⟩ := hasRank_of_preconnected (R := R) (C.A1 ⧸ Ideal.span {C.y1 ^ n})
  exact ⟨e, fun u v hv => HasRank.of_equiv (C.eV u v n hv).symm he⟩

/-- **The steps along `D = div(s)` have one constant rank** (`= deg D`). -/
theorem dRank (w : C.A01ˣ) {s0 : C.A0} {c : C.A1} (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c)) :
    ∃ d, ∀ (u v : C.A01ˣ) (hv : (v : C.A01) = u * w), HasRank (R := R) (C.sDiv u v w hv hs).V d := by
  have h1 : (w : C.A01) = ((1 : C.A01ˣ) : C.A01) * w := by rw [Units.val_one, one_mul]
  haveI : Module.FinitePresentation R (C.A0 ⧸ Ideal.span {s0}) :=
    Module.FinitePresentation.of_equiv (C.sV 1 w w hs h1)
  haveI := C.flat_quot_s0 w hs
  haveI : Module.Projective R (C.A0 ⧸ Ideal.span {s0}) :=
    Module.Flat.projective_of_finitePresentation (R := R)
  obtain ⟨d, hd⟩ := hasRank_of_preconnected (R := R) (C.A0 ⧸ Ideal.span {s0})
  exact ⟨d, fun u v hv => HasRank.of_equiv (C.sV u v w hs hv).symm hd⟩

/-- Comparing two steps along `nE` (both `≅ A₁/yⁿ`, via the chart-`1` frames). -/
def eSwap (u v u' v' : C.A01ˣ) (n : ℕ) (hv : (v : C.A01) = u * ↑(C.xU ^ n))
    (hv' : (v' : C.A01) = u' * ↑(C.xU ^ n)) :
    (C.eDiv u v n hv).V ≃ₗ[R] (C.eDiv u' v' n hv').V :=
  (C.eV u v n hv).trans (C.eV u' v' n hv').symm

/-- Comparing two steps along `D` (both `≅ A₀/s₀`, via the chart-`0` frames). -/
def sSwap (u v u' v' w : C.A01ˣ) {s0 : C.A0} {c : C.A1}
    (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c)) (hv : (v : C.A01) = u * w)
    (hv' : (v' : C.A01) = u' * w) : (C.sDiv u v w hv hs).V ≃ₗ[R] (C.sDiv u' v' w hv' hs).V :=
  (C.sV u v w hs hv).trans (C.sV u' v' w hs hv').symm

end P1Cover


/-! ### General biadditivity for every line bundle on the cover -/

namespace P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

set_option maxHeartbeats 8000000 in
/-- **Biadditivity `⟨a ⊗ b, t⟩ ≅ ⟨a, t⟩ ⊗ ⟨b, t⟩` for all line bundles `L_a`, `L_b`, `L_t`**,
from a moving section `s = (s₀, 1 + y c)` of `L_t(nE)`: the presentation
`L_t ≅ 𝒪(div s − nE)` (steps `eDiv` along `nE`, `sDiv` along `div s`) fed into D3b-2's
`pairDetBiadd`. The restriction isomorphisms on `nE` and `D` come from the chart frames
(`Γ ≅ A₁/yⁿ`, resp. `A₀/s₀`, for every bundle). -/
def biaddOfSection (a b t : C.A01ˣ) (n : ℕ) {s0 : C.A0} {c : C.A1}
    (hw : C.ρ0 s0 = ↑(t * C.xU ^ n) * C.ρ1 (1 + C.y1 * c)) :
    pairDet (C.L 1) (C.L (a * b)) (C.L t) (C.L (a * b * t)) ≃ₗ[R]
      pairDet (C.L 1) (C.L a) (C.L t) (C.L (a * t)) ⊗[R]
        pairDet (C.L 1) (C.L b) (C.L t) (C.L (b * t)) :=
  pairDetBiadd
    (C.eDiv 1 (C.xU ^ n) n (by simp))
    (C.eDiv a (a * C.xU ^ n) n (by simp))
    (C.eDiv b (b * C.xU ^ n) n (by simp))
    (C.eDiv (a * b) (a * b * C.xU ^ n) n (by simp))
    (C.eDiv t (t * C.xU ^ n) n (by simp))
    (C.eDiv (a * t) (a * (t * C.xU ^ n)) n (by simp [mul_assoc]))
    (C.eDiv (b * t) (b * (t * C.xU ^ n)) n (by simp [mul_assoc]))
    (C.eDiv (a * b * t) (a * b * (t * C.xU ^ n)) n (by simp [mul_assoc]))
    (C.sDiv 1 (t * C.xU ^ n) (t * C.xU ^ n) (by simp) hw)
    (C.sDiv a (a * (t * C.xU ^ n)) (t * C.xU ^ n) (by simp) hw)
    (C.sDiv b (b * (t * C.xU ^ n)) (t * C.xU ^ n) (by simp) hw)
    (C.sDiv (a * b) (a * b * (t * C.xU ^ n)) (t * C.xU ^ n) (by simp) hw)
    ((C.eRank n).choose_spec _ _ _) ((C.eRank n).choose_spec _ _ _)
    ((C.eRank n).choose_spec _ _ _) ((C.eRank n).choose_spec _ _ _)
    ((C.eRank n).choose_spec _ _ _) ((C.eRank n).choose_spec _ _ _)
    ((C.eRank n).choose_spec _ _ _) ((C.eRank n).choose_spec _ _ _)
    ((C.dRank _ hw).choose_spec _ _ _) ((C.dRank _ hw).choose_spec _ _ _)
    ((C.dRank _ hw).choose_spec _ _ _) ((C.dRank _ hw).choose_spec _ _ _)
    (TensorProduct.congr (extEquiv _ (C.eSwap _ _ _ _ _ _ _)) (extEquiv _ (C.eSwap _ _ _ _ _ _ _)))
    (TensorProduct.congr (extEquiv _ (C.eSwap _ _ _ _ _ _ _)) (extEquiv _ (C.eSwap _ _ _ _ _ _ _)))
    (TensorProduct.congr (extEquiv _ (C.eSwap _ _ _ _ _ _ _)) (extEquiv _ (C.eSwap _ _ _ _ _ _ _)))
    (TensorProduct.congr (extEquiv _ (C.eSwap _ _ _ _ _ _ _)) (extEquiv _ (C.eSwap _ _ _ _ _ _ _)))
    (TensorProduct.congr (extEquiv _ (C.sSwap _ _ _ _ _ hw _ _))
      (extEquiv _ (C.sSwap _ _ _ _ _ hw _ _)))

/-- **General biadditivity of `⟨,⟩` on curves finite and locally free over `ℙ¹_R`** (connected
base): for **all** chart-trivial line bundles `L_a`, `L_b`, `L_t`,
`⟨L_a ⊗ L_b, L_t⟩ ≅ ⟨L_a, L_t⟩ ⊗ ⟨L_b, L_t⟩`. The moving section exists uniformly over `R`
(`exists_section`); with symmetry (`pairDetComm`) the same holds in the other slot. -/
theorem biadd (a b t : C.A01ˣ) :
    Nonempty (pairDet (C.L 1) (C.L (a * b)) (C.L t) (C.L (a * b * t)) ≃ₗ[R]
      pairDet (C.L 1) (C.L a) (C.L t) (C.L (a * t)) ⊗[R]
        pairDet (C.L 1) (C.L b) (C.L t) (C.L (b * t))) := by
  obtain ⟨N, hN⟩ := C.exists_section t
  obtain ⟨s0, c, hs⟩ := hN (N + 1) (by omega)
  have hw : C.ρ0 s0 = ↑(t * C.xU ^ (N + 1)) * C.ρ1 (1 + C.y1 * c) := by
    rw [hs, Units.val_mul, Units.val_pow_eq_pow_val]; rfl
  exact ⟨C.biaddOfSection a b t (N + 1) hw⟩

end P1Cover

end ArithCoh.Deligne
