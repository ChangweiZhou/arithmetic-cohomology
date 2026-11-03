import RequestProject.Deligne.OmegaPrincipalChart

/-!
# Localizing a chart-0 functional to the overlap; perfectness on the overlap (worker I)

On a `P1Cover C`, for `η₀ : A₀ → R[x]` that is `R[x]`-linear:
* `frame01`: the overlap frame is `ρ₀` of the chart-0 frame;
* `theta_mul_of`: an `R[x^±]`-linear `Θ` on `A₀₁` expands in the overlap frame;
* `loc0 C η₀`: the `R[x^±]`-linear extension of `η₀` to `A₀₁` (`loc0_T`, `loc0_rho0`), unique
  (`loc0_unique`);
* `dco C Θ`: the overlap dual coordinates `z ↦ (Θ(z bᵢ))ᵢ` (the map in `OmegaData.bij`);
* **`dco_bijective`**: if the chart-0 dual coordinates of `η₀` are bijective (principal trace
  dual on `U₀`), the overlap ones of `loc0 η₀` are. Proof: the matrix of `dco ∘ e₀₁⁻¹` is the image
  of an invertible matrix over `R[x]` (`N N' = 1`, then `mul_eq_one_comm`).

**General**: every `P1Cover`, any commutative ring.
-/

noncomputable section
open Polynomial Matrix
universe u

namespace ArithCoh.Deligne.RR.P1C.OP

open LaurentPolynomial

variable {R : Type u} [CommRing R] (C : P1Cover R)

/-- The overlap frame `bᵢ = e₀₁⁻¹(eᵢ)` is the restriction of the chart-0 frame. -/
theorem frame01 (i : Fin C.d) : C.e01.symm (Pi.single i 1) = C.ρ0 (fr C.e0 i) := by
  apply C.e01.injective
  rw [LinearEquiv.apply_symm_apply, C.hr0, LinearEquiv.apply_symm_apply]
  funext k; simp [iA_apply, Pi.single_apply]

/-- An `R[x^±]`-linear functional on `A₀₁` expands in the overlap frame:
`Θ(a z) = Σₖ (e₀₁ z)ₖ Θ(a bₖ)`. -/
theorem theta_mul_of (Θ : C.A01 →ₗ[R] R[T;T⁻¹]) (hΘ : ∀ a, Θ (C.ρ0 C.x0 * a) = T 1 * Θ a)
    (a z : C.A01) : Θ (a * z) = ∑ k, C.e01 z k * Θ (a * C.e01.symm (Pi.single k 1)) := by
  have hT : ∀ v, (Θ ∘ₗ LinearMap.mulLeft R a ∘ₗ C.e01.symm.toLinearMap) ((T 1 : R[T;T⁻¹]) • v) =
      (T 1 : R[T;T⁻¹]) * (Θ ∘ₗ LinearMap.mulLeft R a ∘ₗ C.e01.symm.toLinearMap) v := by
    intro v
    have : C.e01.symm ((T 1 : R[T;T⁻¹]) • v) = C.ρ0 C.x0 * C.e01.symm v := by
      apply C.e01.injective
      rw [C.he01, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulLeft_apply, this]
    rw [mul_left_comm, hΘ]
  have := fun_sum_single _ hT (C.e01 z)
  simpa using this

/-- **The localization of `η₀` to the overlap**: the `R[x^±]`-linear extension
`Θ(z) = Σⱼ (e₀₁ z)ⱼ η₀(bⱼ)`. -/
def loc0 (η : C.A0 →ₗ[R] R[X]) : C.A01 →ₗ[R] R[T;T⁻¹] :=
  ∑ j, LinearMap.mulRight R (toLaurent (η (fr C.e0 j))) ∘ₗ LinearMap.proj j ∘ₗ
    C.e01.toLinearMap

theorem loc0_apply (η : C.A0 →ₗ[R] R[X]) (z : C.A01) :
    loc0 C η z = ∑ j, C.e01 z j * toLaurent (η (fr C.e0 j)) := by
  simp [loc0]

theorem loc0_T (η : C.A0 →ₗ[R] R[X]) (a : C.A01) :
    loc0 C η (C.ρ0 C.x0 * a) = T 1 * loc0 C η a := by
  simp only [loc0_apply, C.he01, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

variable {C}

theorem loc0_rho0 {η : C.A0 →ₗ[R] R[X]} (hη : η ∈ trD (R := R) C.x0) (a : C.A0) :
    loc0 C η (C.ρ0 a) = toLaurent (η a) := by
  rw [loc0_apply, C.hr0, trD_expand C.he0 hη a, map_sum]
  simp only [iA_apply, map_mul]

/-- **Uniqueness of the localization**: an `R[x^±]`-linear `Θ` restricting to `η₀` on `A₀` is
`loc0 η₀`. -/
theorem loc0_unique {η : C.A0 →ₗ[R] R[X]} (Θ : C.A01 →ₗ[R] R[T;T⁻¹])
    (hΘ : ∀ a, Θ (C.ρ0 C.x0 * a) = T 1 * Θ a) (h0 : ∀ a, Θ (C.ρ0 a) = toLaurent (η a)) :
    Θ = loc0 C η := by
  refine LinearMap.ext fun z => ?_
  have := theta_mul_of C Θ hΘ 1 z
  simp only [one_mul] at this
  rw [this, loc0_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [frame01, h0]

variable (C) in
/-- The overlap dual coordinates `δ(z)ᵢ = Θ(z bᵢ)` (the map whose bijectivity is `OmegaData.bij`). -/
def dco (Θ : C.A01 →ₗ[R] R[T;T⁻¹]) : C.A01 →ₗ[R] Lam R C.d :=
  LinearMap.pi fun i : Fin C.d => Θ ∘ₗ LinearMap.mulRight R (C.e01.symm (Pi.single i 1))

theorem dco_T {Θ : C.A01 →ₗ[R] R[T;T⁻¹]} (hΘ : ∀ a, Θ (C.ρ0 C.x0 * a) = T 1 * Θ a)
    (z : C.A01) : dco C Θ (C.ρ0 C.x0 * z) = (T 1 : R[T;T⁻¹]) • dco C Θ z := by
  funext i
  simp only [dco, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    Pi.smul_apply, smul_eq_mul, mul_assoc, hΘ]

theorem dco_rho0 {η : C.A0 →ₗ[R] R[X]} (hη : η ∈ trD (R := R) C.x0) (a : C.A0) :
    dco C (loc0 C η) (C.ρ0 a) = iA R C.d (cdual C.e0 η a) := by
  funext i
  simp only [dco, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, frame01,
    ← map_mul, loc0_rho0 hη, iA_apply, cdual]

/-- **Perfectness on the overlap from principality on chart 0**: if `a ↦ (η₀(a bᵢ))ᵢ` is
bijective on `A₀ ≅ R[x]^d`, then `z ↦ (Θ(z bᵢ))ᵢ` is bijective on `A₀₁ ≅ R[x^±]^d`, `Θ = loc0 η₀`.
The matrix of the latter is the image in `R[x^±]` of an invertible matrix over `R[x]`. -/
theorem dco_bijective {η : C.A0 →ₗ[R] R[X]} (hη : η ∈ trD (R := R) C.x0)
    (hb : Function.Bijective (cdual C.e0 η)) : Function.Bijective (dco C (loc0 C η)) := by
  set f : Lam R C.d →ₗ[R] Lam R C.d := dco C (loc0 C η) ∘ₗ C.e01.symm.toLinearMap with hf
  have hfT : ∀ v, f ((T 1 : R[T;T⁻¹]) • v) = (T 1 : R[T;T⁻¹]) • f v := by
    intro v
    have : C.e01.symm ((T 1 : R[T;T⁻¹]) • v) = C.ρ0 C.x0 * C.e01.symm v := by
      apply C.e01.injective
      rw [C.he01, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    simp only [hf, LinearMap.comp_apply, LinearEquiv.coe_coe, this, dco_T (loc0_T C η)]
  set E := LinearEquiv.ofBijective (cdual C.e0 η) hb
  let N := lamMat f
  let N' : Matrix (Fin C.d) (Fin C.d) R[T;T⁻¹] := fun i j => C.e01 (C.ρ0 (E.symm (Pi.single j 1))) i
  have hN : ∀ v, N *ᵥ v = f v := lamMat_mulVec f hfT
  have hcol : ∀ j, N *ᵥ (N' *ᵥ Pi.single j 1) = Pi.single j 1 := by
    intro j
    have h1 : N' *ᵥ Pi.single j 1 = C.e01 (C.ρ0 (E.symm (Pi.single j 1))) := by
      funext i; simp [N']
    rw [h1, hN, hf, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      dco_rho0 hη]
    have h2 : cdual C.e0 η (E.symm (Pi.single j 1)) = Pi.single j 1 := E.apply_symm_apply _
    rw [h2]
    funext k; simp [iA_apply, Pi.single_apply]
  have hNN' : N * N' = 1 := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (hcol j) i
    rw [mulVec_mulVec] at this
    simpa [mulVec_single_one, transpose_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have hN'N : N' * N = 1 := mul_eq_one_comm.mp hNN'
  have hd : ∀ z, dco C (loc0 C η) z = N *ᵥ C.e01 z := fun z => by
    rw [hN, hf, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  refine ⟨fun a b hab => C.e01.injective ?_, fun v => ⟨C.e01.symm (N' *ᵥ v), ?_⟩⟩
  · have := congrArg (fun v => N' *ᵥ v) ((hd a).symm.trans (hab.trans (hd b)))
    simpa [mulVec_mulVec, hN'N] using this
  · rw [hd, LinearEquiv.apply_symm_apply, mulVec_mulVec, hNN', one_mulVec]

end ArithCoh.Deligne.RR.P1C.OP
