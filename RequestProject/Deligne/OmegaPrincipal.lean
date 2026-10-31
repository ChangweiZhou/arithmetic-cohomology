import RequestProject.Deligne.OmegaPrincipalLoc

/-!
# `OmegaData` from a principal trace dual (worker I)

* `dco_g`, **`dco_w_rho1`**: the chart-1 lattice condition `OmegaData.h1` from the ratio
  `η₁ dy = w η₀ dx` on the overlap (D4d-1's convention `dy ↦ x⁻² dx`, `dualM g′ = x⁻² g′ᵀ`).
* **`PrincipalTraceDual C`**: the trace dual `Hom_{𝒪_{ℙ¹}}(π_*𝒪_X, ω_{ℙ¹})` is free of rank one on
  each chart, with generators `η₀`, `η₁` whose ratio on the overlap is the unit `w`.
* **`OmegaData.ofPrincipal P : OmegaData C`**: perfectness from `prin0` and the freeness of `A₀`
  (`dco_bijective`), chart lattices from `prin0`, `prin1` and `ratio`; `ω = L_w`.

**General**: every `P1Cover`, any commutative ring.
-/

noncomputable section
open Polynomial Matrix
universe u

namespace ArithCoh.Deligne.RR.P1C.OP

open LaurentPolynomial

variable {R : Type u} [CommRing R] {C : P1Cover R}

/-- The chart-1 frame in the overlap: `(gᵀ δ(z))ⱼ = Θ(z ρ₁(b¹ⱼ))`. -/
theorem dco_g {Θ : C.A01 →ₗ[R] R[T;T⁻¹]} (hΘ : ∀ a, Θ (C.ρ0 C.x0 * a) = T 1 * Θ a)
    (z : C.A01) (j : Fin C.d) : (C.gᵀ *ᵥ dco C Θ z) j = Θ (z * C.ρ1 (fr C.e1 j)) := by
  rw [theta_mul_of C Θ hΘ z, C.hr1, LinearEquiv.apply_symm_apply, rB_apply]
  have hI : iI R C.d (Pi.single j 1) = Pi.single j 1 := by
    funext k; simp [iI_apply, Pi.single_apply]
  rw [hI]
  simp only [mulVec, dotProduct, transpose_apply, dco, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Pi.single_apply]

/-- **The chart-1 lattice from the ratio**: if `Θ(w ρ₁ c) = x⁻² η₁(c)(x⁻¹)` (`η₁ = w η₀` on the
overlap, `dy ↦ x⁻² dx`), then `δ(w ρ₁ c) = rB (dualM g′) (δ₁ c)`. -/
theorem dco_w_rho1 {Θ : C.A01 →ₗ[R] R[T;T⁻¹]} (hΘ : ∀ a, Θ (C.ρ0 C.x0 * a) = T 1 * Θ a)
    {η : C.A1 →ₗ[R] R[X]} (w : C.A01)
    (hw : ∀ c, Θ (w * C.ρ1 c) = T (-2) * invert (toLaurent (η c))) (c : C.A1) :
    dco C Θ (w * C.ρ1 c) = rB (dualM C.g') (cdual C.e1 η c) := by
  have hgt : C.g'ᵀ * C.gᵀ = 1 := by rw [← transpose_mul, C.hgg, transpose_one]
  have h1 : C.gᵀ *ᵥ dco C Θ (w * C.ρ1 c) =
      (T (-2) : R[T;T⁻¹]) • iI R C.d (cdual C.e1 η c) := by
    funext j
    rw [dco_g hΘ, mul_assoc, ← map_mul, hw]
    simp [iI_apply, cdual]
  rw [← one_mulVec (dco C Θ _), ← hgt, ← mulVec_mulVec, h1, rB_apply, dualM, smul_mulVec,
    mulVec_smul]

end ArithCoh.Deligne.RR.P1C.OP

namespace ArithCoh.Deligne.RR.P1C

open LaurentPolynomial OP

variable {R : Type u} [CommRing R]

variable (C : P1Cover R) in
/-- **The trace dual of `π_*𝒪_X` is principal on both charts, with ratio `w` on the overlap.**
* `η₀ ∈ Hom_{R[x]}(A₀, R[x])` generates it freely as an `A₀`-module (`prin0`: `a ↦ η₀(a·)` is
  bijective onto `Hom_{R[x]}(A₀, R[x])`), i.e. `ω_X|_{U₀} = A₀ η₀ dx`;
* `η₁ ∈ Hom_{R[y]}(A₁, R[y])` likewise (`prin1`), `ω_X|_{U₁} = A₁ η₁ dy`;
* `ratio`: on the overlap, `η₁ dy = w · η₀ dx`, with D4d-1's convention `dy ↦ x⁻² dx` (the sign
  of `dy = −x⁻² dx` is dropped, as in `dualM g′ = x⁻² g′ᵀ`; it can be absorbed in `w`). Here
  `loc0 C η₀` is the `R[x^±]`-linear extension of `η₀` to `A₀₁` (`loc0_rho0`, `loc0_unique`). -/
structure PrincipalTraceDual where
  η0 : C.A0 →ₗ[R] R[X]
  lin0 : η0 ∈ trD (R := R) C.x0
  prin0 : Function.Bijective (trDualMap C.x0 η0 lin0)
  η1 : C.A1 →ₗ[R] R[X]
  lin1 : η1 ∈ trD (R := R) C.y1
  prin1 : Function.Bijective (trDualMap C.y1 η1 lin1)
  w : C.A01ˣ
  ratio : ∀ c, loc0 C η0 (↑w * C.ρ1 c) = T (-2) * invert (toLaurent (η1 c))

variable {C : P1Cover R}

theorem PrincipalTraceDual.bij0 (P : PrincipalTraceDual C) :
    Function.Bijective (cdual C.e0 P.η0) := (principal_iff C.he0 _ _).mp P.prin0

theorem PrincipalTraceDual.bij1 (P : PrincipalTraceDual C) :
    Function.Bijective (cdual C.e1 P.η1) := (principal_iff C.he1 _ _).mp P.prin1

/-- **`OmegaData` from a principal trace dual.** `Θ = loc0 η₀`, `ω = L_w`; perfectness on the
overlap is `dco_bijective` (from `prin0` and the freeness of `A₀`); the chart lattices are the
inverses of the dual coordinates `δ₀`, `δ₁`. -/
def OmegaData.ofPrincipal (P : PrincipalTraceDual C) : OmegaData C where
  w := P.w
  Θ := loc0 C P.η0
  hΘ := loc0_T C P.η0
  bij := dco_bijective P.lin0 P.bij0
  c0 := (LinearEquiv.ofBijective (cdual C.e0 P.η0) P.bij0).symm
  h0 n := by
    change dco C (loc0 C P.η0) (C.ρ0 _) = _
    rw [dco_rho0 P.lin0]
    exact congrArg (iA R C.d) ((LinearEquiv.ofBijective (cdual C.e0 P.η0) P.bij0).apply_symm_apply n)
  c1 := (LinearEquiv.ofBijective (cdual C.e1 P.η1) P.bij1).symm
  h1 n := by
    change dco C (loc0 C P.η0) (↑P.w * C.ρ1 _) = _
    rw [dco_w_rho1 (loc0_T C P.η0) _ P.ratio]
    exact congrArg (rB (dualM C.g'))
      ((LinearEquiv.ofBijective (cdual C.e1 P.η1) P.bij1).apply_symm_apply n)

theorem OmegaData.ofPrincipal_w (P : PrincipalTraceDual C) : (OmegaData.ofPrincipal P).w = P.w :=
  rfl

end ArithCoh.Deligne.RR.P1C
