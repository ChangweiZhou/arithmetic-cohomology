import RequestProject.Deligne.RROmega
import RequestProject.Deligne.SerreRank

/-!
# Rank Serre duality on a `P1Cover` over a field (A06, target 1)

`C : P1Cover k` over a field, `ω = L_w` the chart-trivial trace dual of `π_*𝒪` (`OmegaData`,
`RROmega.lean`), `L_t` a chart-trivial line bundle. `H⁰`, `H¹` are the two-chart Čech groups
`ker`, `coker` of `cech2 (C.L t).r0 (C.L t).r1 : A₀ × A₁ → A₀₁`.

* `sD_cech_iso`: the Čech complex of `L_t` on the curve is that of `π_* L_t` on `ℙ¹` (`sD t`).
* **`p1Cover_finrank_h1_eq_h0_omega`**: `dim H¹(L_t) = dim H⁰(ω ⊗ L_t⁻¹)`;
* **`p1Cover_finrank_h0_eq_h1_omega`**: `dim H⁰(L_t) = dim H¹(ω ⊗ L_t⁻¹)`;
* `p1Cover_finrank_h1_unit_eq_h0_omega`, `p1Cover_finrank_h0_unit_eq_h1_omega`: `t = 1`.

Proof: `traceDualOf Ω t` identifies `C(ω ⊗ L_t⁻¹)` with the dual side of `sD t`;
`p1Bundle_isSerreDuality` (via `(sD t).duality`) is the quasi-isomorphism `C(ω ⊗ L⁻¹) → C(L)^∨[−1]`;
`SerreData.finrank_h0_dual_eq_h1` takes cohomology over `k`.
-/

noncomputable section
open Module
namespace ArithCoh.Deligne.RR.P1C
universe u

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

/-- The Čech complex of `L_t` on the curve is that of `π_* L_t` on `ℙ¹` (coordinates `e₀, e₁, e₀₁`). -/
theorem sD_cech_iso (t : C.A01ˣ) :
    IsQIso (cech2 (sD C t).r0 (sD C t).r1) (cech2 (C.L t).r0 (C.L t).r1)
      ((C.e0.prodCongr C.e1).symm.toLinearMap) C.e01.symm.toLinearMap :=
  isQIso_of_iso (C.e0.prodCongr C.e1).symm C.e01.symm (LinearMap.ext fun x =>
    C.e01.injective (by
      obtain ⟨a, b⟩ := x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        cech2_apply, map_sub, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply]
      change _ = C.e01 (↑t * C.ρ1 (C.e1.symm b)) - C.e01 (C.ρ0 (C.e0.symm a))
      rw [C.bm_spec, C.hr0, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rfl))

end ArithCoh.Deligne.RR.P1C

namespace ArithCoh.Deligne.RR.P1C
variable {k : Type u} [Field k] {C : P1Cover k}

/-- `H¹(L_t) ≃ H¹(π_* L_t)`: the curve's Čech `H¹` is that of the ℙ¹-data `sD t`. -/
theorem finrank_h1_sD (t : C.A01ˣ) :
    finrank k ((sD C t).M01 ⧸ LinearMap.range (cech2 (sD C t).r0 (sD C t).r1)) =
      finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L t).r0 (C.L t).r1)) :=
  (sD_cech_iso C t).cohH1Equiv.finrank_eq

theorem finrank_h0_sD (t : C.A01ˣ) :
    finrank k (LinearMap.ker (cech2 (sD C t).r0 (sD C t).r1)) =
      finrank k (LinearMap.ker (cech2 (C.L t).r0 (C.L t).r1)) :=
  (sD_cech_iso C t).cohH0Equiv.finrank_eq

/-- **Rank Serre duality on a `P1Cover` over a field**, `h¹(L_t) = h⁰(ω ⊗ L_t⁻¹)`, `ω = L_w` the
trace dual of `π_*𝒪` (`OmegaData`). Derived from D4d-1's `p1Bundle_isSerreDuality` (in `sD`)
transported along `traceDualOf`. -/
theorem p1Cover_finrank_h1_eq_h0_omega (Ω : OmegaData C) (t : C.A01ˣ) :
    finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L t).r0 (C.L t).r1)) =
      finrank k (LinearMap.ker (cech2 (C.L (Ω.w * t⁻¹)).r0 (C.L (Ω.w * t⁻¹)).r1)) := by
  have hT := isQIso_of_iso (traceDualOf Ω t).τ0 (traceDualOf Ω t).τ1 (traceDualOf Ω t).hτ
  rw [← finrank_h1_sD, ← (sD C t).finrank_h0_dual_eq_h1]
  exact hT.cohH0Equiv.finrank_eq

/-- **Rank Serre duality on a `P1Cover`, other degree**: `h⁰(L_t) = h¹(ω ⊗ L_t⁻¹)`. -/
theorem p1Cover_finrank_h0_eq_h1_omega (Ω : OmegaData C) (t : C.A01ˣ) :
    finrank k (LinearMap.ker (cech2 (C.L t).r0 (C.L t).r1)) =
      finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L (Ω.w * t⁻¹)).r0 (C.L (Ω.w * t⁻¹)).r1)) := by
  have hT := isQIso_of_iso (traceDualOf Ω t).τ0 (traceDualOf Ω t).τ1 (traceDualOf Ω t).hτ
  rw [← finrank_h0_sD, ← (sD C t).finrank_h1_dual_eq_h0]
  exact hT.cohH1Equiv.finrank_eq

/-- **`h¹(𝒪) = h⁰(ω)`** on a `P1Cover` over a field (`𝒪 = L_1`, `ω = L_w`). -/
theorem p1Cover_finrank_h1_unit_eq_h0_omega (Ω : OmegaData C) :
    finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L 1).r0 (C.L 1).r1)) =
      finrank k (LinearMap.ker (cech2 (C.L Ω.w).r0 (C.L Ω.w).r1)) := by
  have h := p1Cover_finrank_h1_eq_h0_omega Ω 1
  rwa [inv_one, mul_one] at h

/-- **`h⁰(𝒪) = h¹(ω)`** on a `P1Cover` over a field. -/
theorem p1Cover_finrank_h0_unit_eq_h1_omega (Ω : OmegaData C) :
    finrank k (LinearMap.ker (cech2 (C.L 1).r0 (C.L 1).r1)) =
      finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L Ω.w).r0 (C.L Ω.w).r1)) := by
  have h := p1Cover_finrank_h0_eq_h1_omega Ω 1
  rwa [inv_one, mul_one] at h

end ArithCoh.Deligne.RR.P1C
