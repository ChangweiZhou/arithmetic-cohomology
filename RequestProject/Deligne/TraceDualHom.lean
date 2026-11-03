import RequestProject.Deligne.OmegaPrincipal

/-!
# A06 M5a: `(π_* 𝒪)^∨ ⊗ ω_{ℙ¹}` as trace functionals, and its coordinates

For a `P1Cover R` (`A₀ ≅ R[x]^d`, `A₁ ≅ R[y]^d`, `A₀₁ ≅ R[x^±]^d`), the sections of
`Hom_{𝒪_{ℙ¹}}(π_* 𝒪, ω_{ℙ¹})` are:
* on `U₀`: `trD x₀ = Hom_{R[x]}(A₀, R[x])` (the coefficient of `dx`);
* on `U₁`: `trD y₁ = Hom_{R[y]}(A₁, R[y])` (the coefficient of `dy`);
* on the overlap: `hom01 C = Hom_{R[x^±]}(A₀₁, R[x^±])` (the coefficient of `dx`).

Restriction from `U₀` is extension of scalars; restriction from `U₁` is extension of scalars
followed by `dy ↦ x⁻² dx` (D4d-1's convention, the sign dropped as in `dualM g′`).

**Proved.**
* `ev01 : hom01 C ≃ₗ[R] Λ`, `Θ ↦ (Θ(bᵢ))ᵢ` on the overlap frame;
* `res0`, `res1`: the restriction maps, with `ev01 ∘ res0 = iA ∘ trDEv` and
  `ev01 ∘ res1 = rB (dualM g′) ∘ trDEv` (`ev01_res0`, `ev01_res1`). These are the dual side
  `s0`, `s1` of D4d-1's Serre data;
* `res0_eq` / `res1_eq`: the characterization by values. `res0 η` is the unique `Θ` with
  `Θ(ρ₀ a) = η(a)`, and `res1 η` the unique `Θ` with `Θ(ρ₁ c) = x⁻² η(c)(x⁻¹)`.
-/

noncomputable section
open Polynomial Matrix LaurentPolynomial
universe u

namespace ArithCoh.Deligne.A06.TDH

open ArithCoh.Deligne.RR.P1C ArithCoh.Deligne.RR.P1C.OP

variable {R : Type u} [CommRing R] (C : P1Cover R)

/-- `Hom_{R[x^±]}(A₀₁, R[x^±])`: the `R`-linear functionals commuting with `x`. -/
def hom01 : Submodule R (C.A01 →ₗ[R] R[T;T⁻¹]) where
  carrier := {Θ | ∀ a, Θ (C.ρ0 C.x0 * a) = T 1 * Θ a}
  add_mem' {φ ψ} hφ hψ a := by simp [hφ a, hψ a, mul_add]
  zero_mem' a := by simp
  smul_mem' c φ hφ a := by simp [hφ a]

/-- **`Hom_{R[x^±]}(A₀₁, R[x^±]) ≅ R[x^±]^d`**, `Θ ↦ (Θ(bᵢ))ᵢ` on the overlap frame. -/
def ev01 : hom01 C ≃ₗ[R] Lam R C.d where
  toFun Θ i := Θ.1 (C.e01.symm (Pi.single i 1))
  map_add' Θ Ψ := rfl
  map_smul' c Θ := rfl
  invFun v := ⟨∑ j, LinearMap.mulRight R (v j) ∘ₗ LinearMap.proj j ∘ₗ C.e01.toLinearMap,
    fun a => by
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.proj_apply, LinearMap.mulRight_apply, C.he01, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]⟩
  left_inv Θ := Subtype.ext <| LinearMap.ext fun z => by
    have h := theta_mul_of C Θ.1 Θ.2 1 z
    simp only [one_mul] at h
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.proj_apply, LinearMap.mulRight_apply]
    exact h.symm
  right_inv v := funext fun i => by
    simp [Pi.single_apply]

/-- Restriction from `U₀`: extension of scalars (coordinates `iA`). -/
def res0 : trD (R := R) C.x0 →ₗ[R] hom01 C :=
  (ev01 C).symm.toLinearMap ∘ₗ iA R C.d ∘ₗ (trDEv C.he0).toLinearMap

/-- Restriction from `U₁`: extension of scalars and `dy ↦ x⁻² dx` (coordinates `rB (dualM g′)`). -/
def res1 : trD (R := R) C.y1 →ₗ[R] hom01 C :=
  (ev01 C).symm.toLinearMap ∘ₗ rB (dualM C.g') ∘ₗ (trDEv C.he1).toLinearMap

theorem ev01_res0 (η : trD (R := R) C.x0) : ev01 C (res0 C η) = iA R C.d (trDEv C.he0 η) := by
  simp [res0]

theorem ev01_res1 (η : trD (R := R) C.y1) :
    ev01 C (res1 C η) = rB (dualM C.g') (trDEv C.he1 η) := by
  simp [res1]

variable {C}

/-- **`res0 η` is the extension of `η`**: any `Θ` with `Θ(ρ₀ a) = η(a)` equals it. -/
theorem res0_eq (η : trD (R := R) C.x0) (Θ : hom01 C)
    (h : ∀ a, Θ.1 (C.ρ0 a) = toLaurent (η.1 a)) : res0 C η = Θ := by
  apply (ev01 C).injective
  rw [ev01_res0]
  funext i
  change toLaurent (η.1 (fr C.e0 i)) = Θ.1 (C.e01.symm (Pi.single i 1))
  rw [frame01, h]

/-- **`res1 η` is the twisted extension of `η`**: any `Θ` with `Θ(ρ₁ c) = x⁻² η(c)(x⁻¹)`
equals it (`dco_w_rho1` at `w = 1`, `c = 1`). -/
theorem res1_eq (η : trD (R := R) C.y1) (Θ : hom01 C)
    (h : ∀ c, Θ.1 (C.ρ1 c) = T (-2) * invert (toLaurent (η.1 c))) : res1 C η = Θ := by
  apply (ev01 C).injective
  rw [ev01_res1]
  have hd := dco_w_rho1 (C := C) Θ.2 (η := η.1) 1 (fun c => by rw [one_mul]; exact h c) 1
  rw [map_one, one_mul] at hd
  have hc : cdual C.e1 η.1 1 = trDEv C.he1 η := by
    funext j; simp [cdual, trDEv]
  rw [hc] at hd
  rw [← hd]
  funext i
  simp [dco, ev01]

end ArithCoh.Deligne.A06.TDH
