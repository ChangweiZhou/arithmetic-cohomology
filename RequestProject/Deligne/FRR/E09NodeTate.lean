import RequestProject.Deligne.FRR.E09Node
import RequestProject.Deligne.FRR.E09Tate
import Mathlib.RingTheory.OrderOfVanishing
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # E09 (b'): node thickness of the specialised Tate curve is `v(Δ_min) = v(q₀)` (worker wF1)

* `frrNode_ord_eq_addVal`: over a DVR, `ord R x = ℓ_R(R/(x)) = v(x)`.
* `frrNode_tate_jacobian`: for `φ : ℤ⟦q⟧ → R` (Henselian local, `q₀ = φ q ∈ 𝔪`) the Jacobian ideal of
  `y² + xy = x³ + a₄x + a₆` localises at its node `(−2c, c)` to `ker(ev_c) + (Δ)`.
* `frrNode_tate_thickness`: over a Henselian (e.g. complete) DVR, the thickness `ℓ_R(R/ev_c(J))` is
  `v(Δ) = v(q₀)`; `Δ` is minimal by `frrTate_baseChange_isMinimal`.
-/

set_option autoImplicit false
noncomputable section
open IsLocalRing

namespace ArithCoh.Deligne.FRR

/-- In a DVR the length `ord R x = ℓ(R/(x))` is the normalised valuation `v(x)`. -/
theorem frrNode_ord_eq_addVal {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (x : R) (hx : x ≠ 0) : Ring.ord R x = IsDiscreteValuationRing.addVal R x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
  rw [IsDiscreteValuationRing.addVal_def _ u hϖ n rfl]
  have hnz : ∀ m : ℕ, ϖ ^ m ∈ nonZeroDivisors R := fun m =>
    mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hϖ.ne_zero)
  have hu : Ring.ord R (u : R) = 0 := by
    rw [Ring.ord, Module.length_eq_zero_iff, Ideal.span_singleton_eq_top.mpr u.isUnit]
    infer_instance
  have hϖ1 : Ring.ord R ϖ = 1 := by
    rw [Ring.ord, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
    haveI : IsSimpleModule R (R ⧸ maximalIdeal R) :=
      (isSimpleModule_iff_isCoatom).mpr (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R))
    exact Module.length_eq_one R _
  have key : ∀ m : ℕ, Ring.ord R (ϖ ^ m) = m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Nat.cast_zero, Ring.ord, Module.length_eq_zero_iff, Ideal.span_singleton_one]
      infer_instance
    | succ m ih =>
      have h1 : ϖ ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero
      rw [pow_succ, Ring.ord_mul R h1, ih, hϖ1]; norm_cast
  rw [Ring.ord_mul R (hnz n), hu, key, zero_add]


open PowerSeries in
/-- `a₄ = q·A`, `a₆ = q·B` with `B` a unit, for the Tate curve. -/
theorem frrNode_tate_factor : ∃ A B : PowerSeries ℤ, IsUnit B ∧
    frrTateA4 = X * A ∧ frrTateA6 = X * B := by
  obtain ⟨A, hA⟩ := X_dvd_iff.mpr frrTateA4_constantCoeff
  obtain ⟨B, hB⟩ := X_dvd_iff.mpr frrTateA6_constantCoeff
  have hB0 : constantCoeff B = -1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_succ_X_mul, ← hB, frrTateA6_coeff_one]
  exact ⟨A, B, by rw [isUnit_iff_constantCoeff, hB0]; exact isUnit_one.neg, hA, hB⟩

variable {R : Type*} [CommRing R]

open PowerSeries in
/-- **The Jacobian ideal of the specialised Tate equation at its node is `(Δ)`.** For
`φ : ℤ⟦q⟧ → R` into a Henselian local ring with `q₀ = φ q ∈ 𝔪`, the curve
`y² + xy = x³ + a₄x + a₆` (`a₁ = 1`, `a₂ = a₃ = 0`) has a point `(−2c, c)`, `c ∈ (q₀)`, at which,
after inverting `s` (`s(c)` a unit), `J = ker(ev_c) + (Δ)`. -/
theorem frrNode_tate_jacobian [HenselianLocalRing R] (φ : PowerSeries ℤ →+* R)
    (hq : φ X ∈ maximalIdeal R) :
    ∃ c : R, c ∈ Ideal.span {φ X} ∧ IsUnit (frrNodePt c (frrNodeUnit c)) ∧
      (∀ p ∈ RingHom.ker (frrNodePt c),
        frrNodeUnit c * p ∈ frrNodeJac (frrTateCurve.map φ).a₄ (frrTateCurve.map φ).a₆) ∧
      (frrNodeJac (frrTateCurve.map φ).a₄ (frrTateCurve.map φ).a₆).map (frrNodePt c) =
        Ideal.span {(frrTateCurve.map φ).Δ} := by
  obtain ⟨A, B, hB, hA4, hA6⟩ := frrNode_tate_factor
  have e4 : (frrTateCurve.map φ).a₄ = φ X * φ A := by
    rw [← map_mul, ← hA4]; rfl
  have e6 : (frrTateCurve.map φ).a₆ = φ X * φ B := by
    rw [← map_mul, ← hA6]; rfl
  obtain ⟨u, hu⟩ := (frrTate_map_Δ_associated φ).1
  have hΔ : Ideal.span {(frrTateCurve.map φ).Δ} = Ideal.span {φ X} := by
    rw [← hu, Ideal.span_singleton_mul_right_unit u.isUnit]
  rw [e4, e6, hΔ]
  exact frrNode_jacobian_thickness (φ X) (φ A) (φ B) hq (hB.map φ)

open PowerSeries in
/-- **Thickness `= v(Δ) = v(q₀)`** over a Henselian DVR (e.g. a complete one): the length of
`R/ev_c(J)`, the local ring of the Jacobian quotient at the node, is `v(Δ_min) = v(q₀)`. -/
theorem frrNode_tate_thickness [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (φ : PowerSeries ℤ →+* R) (hq : φ X ∈ maximalIdeal R) (hq0 : φ X ≠ 0) :
    ∃ c : R, c ∈ Ideal.span {φ X} ∧ IsUnit (frrNodePt c (frrNodeUnit c)) ∧
      (∀ p ∈ RingHom.ker (frrNodePt c),
        frrNodeUnit c * p ∈ frrNodeJac (frrTateCurve.map φ).a₄ (frrTateCurve.map φ).a₆) ∧
      Module.length R (R ⧸ (frrNodeJac (frrTateCurve.map φ).a₄
        (frrTateCurve.map φ).a₆).map (frrNodePt c)) =
        IsDiscreteValuationRing.addVal R (frrTateCurve.map φ).Δ ∧
      IsDiscreteValuationRing.addVal R (frrTateCurve.map φ).Δ =
        IsDiscreteValuationRing.addVal R (φ X) := by
  obtain ⟨c, h1, h2, h3, h4⟩ := frrNode_tate_jacobian φ hq
  obtain ⟨u, hu⟩ := (frrTate_map_Δ_associated φ).1
  have hval : IsDiscreteValuationRing.addVal R (frrTateCurve.map φ).Δ =
      IsDiscreteValuationRing.addVal R (φ X) := by
    rw [← hu, AddValuation.map_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit u, add_zero]
  have hΔ0 : (frrTateCurve.map φ).Δ ≠ 0 := by
    rw [← hu] at hq0; exact left_ne_zero_of_mul hq0
  refine ⟨c, h1, h2, h3, ?_, hval⟩
  rw [h4]; exact frrNode_ord_eq_addVal _ hΔ0

end ArithCoh.Deligne.FRR
