import RequestProject.Deligne.P1CoverSerreRank
import RequestProject.Deligne.Degree
import RequestProject.Deligne.FRR.C01Core

/-! # C01 (§5, p.410): `deg ω_D = −2χ(O_D)` on a curve over a field (worker wF1)

A curve `D` over a field `k` presented as a `P1Cover k` (finite locally free over `ℙ¹_k`, two charts),
`ω_D = L_w` the trace dual of `π_*O` (`RR.P1C.OmegaData`), `H⁰, H¹` the two-chart Čech groups.
* `frrC01_h0_finiteDimensional`, `frrC01_h1_finiteDimensional`: `H⁰`, `H¹` of every chart-trivial line
  bundle (`CBun`) are finite-dimensional over `k`;
* `frrC01_eulerChar_eq_finrank`: `χ(B) = h⁰(B) − h¹(B)` (the model Euler characteristic);
* **`frrC01_degL_omega`**: `deg ω_D = −2·χ(O_D)` (Serre duality `P1CoverSerreRank` in both degrees);
* `frrC01_riemannRoch`: `h⁰(L) − h⁰(ω ⊗ L⁻¹) = deg L + χ(O_D)`;
* `frrC01_adjunction_of_p1Cover`, `frrC01_genus_of_p1Cover`: C01's `hadj` and genus formula
  `h¹(O_D) − h⁰(O_D) = ((D,D) + (D,K)) / (2 log q_v)`, from `(D,D) + (D,K) = deg(ω_D)·log q_v`
  (adjunction `ω_D ≅ (ω ⊗ O(D))|_D` with `(D, ·) = deg(·|_D)·log q_v`; OPEN, a hypothesis here).
-/

set_option autoImplicit false
noncomputable section
open Module

namespace ArithCoh.Deligne.FRR
universe u

section Field
variable {k : Type u} [Field k] {A0 A1 : Type u} [CommRing A0] [Algebra k A0] [CommRing A1]
  [Algebra k A1]

theorem frrC01_finrank_of_hasRank {P : Type u} [AddCommGroup P] [Module k P] [Module.Finite k P]
    {n : ℕ} (h : HasRank (R := k) P n) : finrank k P = n := by
  obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := k)).mpr inferInstance
  have := h p
  rwa [rankAtStalk_eq_finrank_of_free] at this

variable (B : CBun k A0 A1)

instance frrC01_h0_finiteDimensional : FiniteDimensional k (LinearMap.ker (cech2 B.r0 B.r1)) :=
  Module.Finite.equiv B.model.cohH0Equiv

instance frrC01_h1_finiteDimensional :
    FiniteDimensional k (B.M01 ⧸ LinearMap.range (cech2 B.r0 B.r1)) :=
  Module.Finite.equiv B.model.cohH1Equiv

/-- `χ(B) = h⁰(B) − h¹(B)` over a field. -/
theorem frrC01_eulerChar_eq_finrank :
    B.eulerChar = (finrank k (LinearMap.ker (cech2 B.r0 B.r1)) : ℤ) -
      finrank k (B.M01 ⧸ LinearMap.range (cech2 B.r0 B.r1)) := by
  rw [← B.model.cohH0Equiv.finrank_eq, ← B.model.cohH1Equiv.finrank_eq]
  have h1 := LinearMap.finrank_range_add_finrank_ker B.dP
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range B.dP)
  rw [Module.finrank_fin_fun] at h2
  rw [frrC01_finrank_of_hasRank B.hP0] at h1
  unfold CBun.eulerChar
  omega

end Field

section Curve
variable {k : Type u} [Field k] {C : P1Cover k}

/-- **`deg ω_D = −2χ(O_D)`** on a `P1Cover` over a field. -/
theorem frrC01_degL_omega (Ω : RR.P1C.OmegaData C) :
    C.degL Ω.w = -2 * (C.L 1).eulerChar := by
  have h1 := RR.P1C.p1Cover_finrank_h1_unit_eq_h0_omega Ω
  have h0 := RR.P1C.p1Cover_finrank_h0_unit_eq_h1_omega Ω
  have e1 : (C.L Ω.w).eulerChar =
      (finrank k (LinearMap.ker (cech2 (C.L Ω.w).r0 (C.L Ω.w).r1)) : ℤ) -
        finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L Ω.w).r0 (C.L Ω.w).r1)) :=
    frrC01_eulerChar_eq_finrank _
  have e0 : (C.L 1).eulerChar =
      (finrank k (LinearMap.ker (cech2 (C.L 1).r0 (C.L 1).r1)) : ℤ) -
        finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L 1).r0 (C.L 1).r1)) :=
    frrC01_eulerChar_eq_finrank _
  unfold P1Cover.degL
  rw [e1, e0, ← h1, ← h0]
  ring

/-- Riemann–Roch with Serre duality: `h⁰(L_t) − h⁰(ω ⊗ L_t⁻¹) = deg L_t + χ(O)`. -/
theorem frrC01_riemannRoch (Ω : RR.P1C.OmegaData C) (t : C.A01ˣ) :
    (finrank k (LinearMap.ker (cech2 (C.L t).r0 (C.L t).r1)) : ℤ) -
      finrank k (LinearMap.ker (cech2 (C.L (Ω.w * t⁻¹)).r0 (C.L (Ω.w * t⁻¹)).r1)) =
      C.degL t + (C.L 1).eulerChar := by
  have h1 := RR.P1C.p1Cover_finrank_h1_eq_h0_omega Ω t
  have e : (C.L t).eulerChar =
      (finrank k (LinearMap.ker (cech2 (C.L t).r0 (C.L t).r1)) : ℤ) -
        finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L t).r0 (C.L t).r1)) :=
    frrC01_eulerChar_eq_finrank _
  unfold P1Cover.degL
  rw [← h1, ← e]
  ring

end Curve

section Adjunction
open ArithCoh.Faltings
variable {k : Type u} [Field k] {C : P1Cover k} {Dv : Type*} [AddCommGroup Dv]
  (I : AdditiveIntersection Dv)

/-- C01's `hadj` from `(D,D) + (D,K) = deg(ω_D)·log q_v`. -/
theorem frrC01_adjunction_of_p1Cover (Ω : RR.P1C.OmegaData C) (D K : Dv) (logq : ℝ)
    (hdeg : I.pair D D + I.pair D K = (C.degL Ω.w : ℝ) * logq) :
    I.pair D D + I.pair D K = -2 * ((C.L 1).eulerChar : ℝ) * logq := by
  rw [hdeg, frrC01_degL_omega Ω]; push_cast; ring

/-- C01's genus formula, `p_a(D) − 1 = h¹(O_D) − h⁰(O_D)`. -/
theorem frrC01_genus_of_p1Cover (Ω : RR.P1C.OmegaData C) (D K : Dv) (logq : ℝ) (hq : logq ≠ 0)
    (hdeg : I.pair D D + I.pair D K = (C.degL Ω.w : ℝ) * logq) :
    (finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L 1).r0 (C.L 1).r1)) : ℝ) -
      finrank k (LinearMap.ker (cech2 (C.L 1).r0 (C.L 1).r1)) =
      (I.pair D D + I.pair D K) / (2 * logq) := by
  have h := frrC01_genus_of_adjunction I D K _ logq hq (frrC01_adjunction_of_p1Cover I Ω D K logq hdeg)
  have e : ((C.L 1).eulerChar : ℝ) =
      (finrank k (LinearMap.ker (cech2 (C.L 1).r0 (C.L 1).r1)) : ℝ) -
        finrank k (C.A01 ⧸ LinearMap.range (cech2 (C.L 1).r0 (C.L 1).r1)) := by
    exact_mod_cast frrC01_eulerChar_eq_finrank (C.L 1)
  rw [← h, e]; ring

end Adjunction

