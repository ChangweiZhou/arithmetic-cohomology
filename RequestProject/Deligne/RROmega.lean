import RequestProject.Deligne.RRSerre

/-!
# `ω` as the trace dual of `π_*𝒪`: canonical local trace duality on a `P1Cover`

* `fun_T_smul`, `fun_laurent_smul`, `fun_sum_single`: an `R`-linear `Λ → R[x^±]` that commutes
  with `x` is `R[x^±]`-linear, so it is determined by its values on the standard basis.
* **`OmegaData C`** is the definition of `ω_X := Hom_{𝒪_{ℙ¹}}(π_*𝒪_X, ω_{ℙ¹})` as
  chart-trivial, written in coordinates. It consists of:
  - the generator functional `Θ : A₀₁ → R[x^±]`, i.e. `η ∈ Hom(π_*𝒪, ω_{ℙ¹})` with `Θ(a) = η(a)`;
  - perfectness of the dual coordinates `δ(z)ᵢ = Θ(z bᵢ)`;
  - the chart lattices `ω|_{U₀} = A₀ η` and `ω|_{U₁} = A₁ w η`. These identify the lattices
    with those of `(π_*𝒪)^∨ ⊗ ω_{ℙ¹}`, using D4d-1's convention `dualM g' = x^{-2} g'ᵀ`.
* **`δ_mul`**: multiplication is self-adjoint for the trace form,
  `δ(u z) = (mulMat u)ᵀ δ(z)`.
* **`traceDualOf Ω t`**: `TraceDual C Ω.w t` for **every** `t`. Its overlap map is `δ⁻¹` and
  its chart maps are those of `ω`. For `t ≠ 1`, `δ_mul` and `dualM_bm'` give
  `dualM (bm' t) = (mulMat t⁻¹)ᵀ dualM g'`.
* **`traceDualOf_pairing`**: the identification intertwines the ℙ¹ residue pairing with the
  curve pairing `Res ∘ Θ`, i.e. `β(e₀₁ z, n) = Res Θ(z · τ₁ n)`. So the Serre duality used is
  the one induced by `Res ∘ Tr`, not an arbitrary isomorphism.
* **`rr12Omega`, `thetaOmega`**: Theorem 9.9(iii) and the theta form. The only remaining
  input is Mumford.

**Scope.** General on `P1Cover` (connected base) whose trace dual `ω` is chart-trivial; this
data is `OmegaData`. Not done here: producing `OmegaData` for a given cover, i.e. a generator
`η` of the trace dual on both charts, for example `η = Tr(·/F'(z))` for monogenic charts, or
the Weierstrass family.
-/

noncomputable section
open TensorProduct Module Polynomial LaurentPolynomial Matrix
universe u

namespace ArithCoh.Deligne.RR.P1C

section Laurent

variable {R : Type u} [CommRing R] {r : ℕ}

theorem fun_T_smul (φ : Lam R r →ₗ[R] R[T;T⁻¹])
    (hφ : ∀ v, φ ((T 1 : R[T;T⁻¹]) • v) = (T 1 : R[T;T⁻¹]) * φ v) (n : ℤ) (v : Lam R r) :
    φ ((T n : R[T;T⁻¹]) • v) = (T n : R[T;T⁻¹]) * φ v := by
  induction n using Int.induction_on generalizing v with
  | zero => simp [T_zero]
  | succ k ih => rw [← ArithCoh.Deligne.T_smul_T_smul, ih, hφ, ← mul_assoc, ← T_add]
  | pred k ih =>
    have h := hφ ((T (-(k : ℤ) - 1) : R[T;T⁻¹]) • v)
    rw [ArithCoh.Deligne.T_smul_T_smul, show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring, ih] at h
    have h2 := congrArg (fun w => (T (-1) : R[T;T⁻¹]) * w) h
    simp only [← mul_assoc, ← T_add] at h2
    rw [show (-1 : ℤ) + 1 = 0 by ring, T_zero, one_mul] at h2
    rw [← h2, show (-1 : ℤ) + -(k : ℤ) = -(k : ℤ) - 1 by ring]

theorem fun_laurent_smul (φ : Lam R r →ₗ[R] R[T;T⁻¹])
    (hφ : ∀ v, φ ((T 1 : R[T;T⁻¹]) • v) = (T 1 : R[T;T⁻¹]) * φ v) (p : R[T;T⁻¹]) (v : Lam R r) :
    φ (p • v) = p * φ v := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_mul]
  | C_mul_T n a =>
    rw [SemigroupAction.mul_smul, ← ArithCoh.Deligne.smul_eq_C_smul, map_smul, fun_T_smul φ hφ,
      ← LaurentPolynomial.smul_eq_C_mul, smul_mul_assoc]

theorem fun_sum_single (φ : Lam R r →ₗ[R] R[T;T⁻¹])
    (hφ : ∀ v, φ ((T 1 : R[T;T⁻¹]) • v) = (T 1 : R[T;T⁻¹]) * φ v) (v : Lam R r) :
    φ v = ∑ j, v j * φ (Pi.single j 1) := by
  have hv : v = ∑ j, v j • (Pi.single j 1 : Lam R r) := by
    ext i n; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => fun_laurent_smul φ hφ _ _

end Laurent

variable {R : Type u} [CommRing R] (C : P1Cover R)

/-- **`ω` as the trace dual of `π_* 𝒪`, chart-trivial, in coordinates.** `Θ : A₀₁ → R[x^±]` is
the trace-dual generator (`Θ(a) = Tr(a η)`, `η` a generator of `ω_X = Hom(π_*𝒪, ω_{ℙ¹})`),
`R[x^±]`-linear. The dual coordinates `δ(z)ᵢ = Θ(z bᵢ)` (`bᵢ` the frame of `π_*𝒪`) are bijective
(perfectness), and carry `ρ₀ A₀` and `w ρ₁ A₁` onto the lattices of `(π_*𝒪)^∨ ⊗ ω_{ℙ¹}`:
`ω_X|_{U₀} = A₀ η`, `ω_X|_{U₁} = A₁ w η`. -/
structure OmegaData where
  w : C.A01ˣ
  Θ : C.A01 →ₗ[R] R[T;T⁻¹]
  hΘ : ∀ a, Θ (C.ρ0 C.x0 * a) = (T 1 : R[T;T⁻¹]) * Θ a
  bij : Function.Bijective (LinearMap.pi fun i : Fin C.d =>
    Θ ∘ₗ LinearMap.mulRight R (C.e01.symm (Pi.single i 1)))
  c0 : (Fin C.d → R[X]) ≃ₗ[R] C.A0
  h0 : ∀ n, (LinearMap.pi fun i : Fin C.d =>
    Θ ∘ₗ LinearMap.mulRight R (C.e01.symm (Pi.single i 1))) (C.ρ0 (c0 n)) = iA R C.d n
  c1 : (Fin C.d → R[X]) ≃ₗ[R] C.A1
  h1 : ∀ n, (LinearMap.pi fun i : Fin C.d =>
    Θ ∘ₗ LinearMap.mulRight R (C.e01.symm (Pi.single i 1))) (↑w * C.ρ1 (c1 n)) =
      rB (dualM C.g') n

variable {C}

/-- The dual coordinates `δ(z)ᵢ = Θ(z bᵢ)`. -/
def OmegaData.δ (Ω : OmegaData C) : C.A01 →ₗ[R] Lam R C.d :=
  LinearMap.pi fun i => Ω.Θ ∘ₗ LinearMap.mulRight R (C.e01.symm (Pi.single i 1))

/-- `v ↦ Θ(a · e₀₁⁻¹ v)` is `R[x^±]`-linear. -/
def OmegaData.φ (Ω : OmegaData C) (a : C.A01) : Lam R C.d →ₗ[R] R[T;T⁻¹] :=
  Ω.Θ ∘ₗ LinearMap.mulLeft R a ∘ₗ C.e01.symm.toLinearMap

theorem OmegaData.φ_T (Ω : OmegaData C) (a : C.A01) (v : Lam R C.d) :
    Ω.φ a ((T 1 : R[T;T⁻¹]) • v) = (T 1 : R[T;T⁻¹]) * Ω.φ a v := by
  have : C.e01.symm ((T 1 : R[T;T⁻¹]) • v) = C.ρ0 C.x0 * C.e01.symm v := by
    apply C.e01.injective; rw [C.he01, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [OmegaData.φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulLeft_apply, this]
  rw [mul_left_comm, Ω.hΘ]

/-- `Θ(a z) = Σᵢ (e₀₁ z)ᵢ Θ(a bᵢ)`. -/
theorem OmegaData.Θ_mul (Ω : OmegaData C) (a z : C.A01) :
    Ω.Θ (a * z) = ∑ j, C.e01 z j * Ω.Θ (a * C.e01.symm (Pi.single j 1)) := by
  have := fun_sum_single (Ω.φ a) (Ω.φ_T a) (C.e01 z)
  simpa [OmegaData.φ] using this

/-- **Self-adjointness of multiplication for the trace form**: `δ(u z) = (mulMat u)ᵀ δ(z)`. -/
theorem OmegaData.δ_mul (Ω : OmegaData C) (u z : C.A01) :
    Ω.δ (u * z) = (C.mulMat u)ᵀ *ᵥ Ω.δ z := by
  funext i
  have hb : C.e01 (u * C.e01.symm (Pi.single i 1)) = C.mulMat u *ᵥ Pi.single i 1 :=
    (P1Cover.mulMat_mulVec C u _).symm
  simp only [OmegaData.δ, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulRight_apply]
  rw [mul_comm u z, mul_assoc, Ω.Θ_mul z, hb, Matrix.mulVec_single_one]
  simp only [mulVec, dotProduct, transpose_apply]
  rfl

theorem dualM_bm' (t : C.A01ˣ) (n : Fin C.d → R[X]) :
    rB (dualM (C.bm' t)) n = (C.mulMat ↑t⁻¹)ᵀ *ᵥ rB (dualM C.g') n := by
  rw [rB_apply, rB_apply, mulVec_mulVec, P1Cover.bm', dualM, dualM, transpose_mul, Matrix.mul_smul]

/-- `δ` as an isomorphism `A₀₁ ≃ Λ` (perfectness of the trace form). -/
def OmegaData.δe (Ω : OmegaData C) : C.A01 ≃ₗ[R] Lam R C.d := LinearEquiv.ofBijective Ω.δ Ω.bij

variable [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

/-- **Local trace duality for every `L_t`, from the trace-dual `ω`**: the overlap map is the
inverse of the dual coordinates `δ` (the same for all `t`), and the chart maps are those of
`ω` itself; for `t ≠ 1` this is `δ_mul` (self-adjointness of multiplication by `t⁻¹`). -/
def traceDualOf (Ω : OmegaData C) (t : C.A01ˣ) : TraceDual C Ω.w t where
  τ0 := Ω.c0.prodCongr Ω.c1
  τ1 := Ω.δe.symm
  hτ := by
    refine LinearMap.ext fun x => Ω.δe.injective ?_
    obtain ⟨n0, n1⟩ := x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, cech2_apply, map_sub]
    erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    change rB (dualM (C.bm' t)) n1 - iA R C.d n0 =
      Ω.δ (↑(Ω.w * t⁻¹) * C.ρ1 (Ω.c1 n1)) - Ω.δ (C.ρ0 (Ω.c0 n0))
    rw [show Ω.δ (C.ρ0 (Ω.c0 n0)) = iA R C.d n0 from Ω.h0 n0, Units.val_mul, mul_comm (Ω.w : C.A01), mul_assoc, Ω.δ_mul]
    change _ = (C.mulMat ↑t⁻¹)ᵀ *ᵥ Ω.δ (↑Ω.w * C.ρ1 (Ω.c1 n1)) - _
    rw [show Ω.δ (↑Ω.w * C.ρ1 (Ω.c1 n1)) = rB (dualM C.g') n1 from Ω.h1 n1, dualM_bm']

/-- **Pairing compatibility**: under `traceDualOf`, the residue pairing of `sD t` on `ℙ¹` is the
curve pairing `Res ∘ Θ` (i.e. `Res ∘ Tr` against `η`): `β(e₀₁ z, n) = Res Θ(z · τ₁ n)`. -/
theorem traceDualOf_pairing (Ω : OmegaData C) (t : C.A01ˣ) (z : C.A01) (n : Lam R C.d) :
    resB R C.d (C.e01 z) n = (Ω.Θ (z * (traceDualOf Ω t).τ1 n)) (-1) := by
  obtain ⟨a, rfl⟩ := Ω.δe.surjective n
  change resB R C.d (C.e01 z) (Ω.δe a) = (Ω.Θ (z * Ω.δe.symm (Ω.δe a))) (-1)
  rw [LinearEquiv.symm_apply_apply, mul_comm, Ω.Θ_mul a z]
  rfl

/-- **Theorem 9.9(iii) on a `P1Cover` with `ω` the chart-trivial trace dual of `π_*𝒪`**:
Serre duality is canonical (pairing-compatible); only Mumford remains. -/
def rr12Omega (Ω : OmegaData C) (t : C.A01ˣ)
    {LE : Type u} [AddCommGroup LE] [Module R LE] [Module.Invertible R LE] (r : ℕ)
    (μ : MumfordIso R (C.L 1).lam (C.pr Ω.w Ω.w)) :
    ⨂[R]^12 LE ⊗[R] ⨂[R]^12 (ic2 R LE (C.L 1).lam (C.L t).lam r) ≃ₗ[R]
      ⨂[R]^r (C.pr Ω.w Ω.w) ⊗[R] ⨂[R]^6 (C.pr t (t * Ω.w⁻¹)) :=
  rr12Trace C (traceDualOf Ω t) (traceDualOf Ω 1) r μ

/-- **Theta form with `ω` the trace dual** (`S = L_s`, `s² = w`): only Mumford remains. -/
def thetaOmega (Ω : OmegaData C) {s : C.A01ˣ} (hw : s * s = Ω.w)
    (μ : MumfordIso R (C.L 1).lam (C.pr Ω.w Ω.w)) :
    ⨂[R]^4 (((C.L s).lam ⊗[R] (C.L s).lam) ⊗[R] (C.L 1).lam) ≃ₗ[R] R :=
  thetaTrace C hw (traceDualOf Ω s) (traceDualOf Ω 1) μ

end ArithCoh.Deligne.RR.P1C
