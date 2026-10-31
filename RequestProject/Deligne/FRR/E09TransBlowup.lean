import RequestProject.Deligne.FRR.E09Trans

/-! # E09: the transition isomorphism is compatible with the resolution charts (worker wF1)

`frrTrans_blowup`: for `1 ≤ i < n`, the `i`-th chart map `R[x,y]/(xy − ϖⁿ) → B` followed by `B → B[1/v]` equals the
`(i+1)`-st chart map followed by `B → B[1/u]` and `frrTrans : B[1/u] → B[1/v]`. So the consecutive resolution
charts glue over the singular model along `frrTransEquiv`. Helpers: `frrChartBlowup_C`, `frrChartN_ringHom_ext`.
-/

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ArithCoh.Deligne.FRR
variable {R : Type*} [CommRing R]

local notation "q₁" ϖ => Ideal.Quotient.mk (Ideal.span {frrChartRel ϖ 1})

theorem frrChartBlowup_C (ϖ : R) (n i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (r : R) :
    frrChartBlowup ϖ n i hi hin (Ideal.Quotient.mk _ (C r)) = (q₁ ϖ) (C r) := by
  simp [frrChartBlowup]

/-- Two ring maps out of `R[x,y]/(xy − ϖⁿ)` agreeing on `R`, `x`, `y` agree. -/
theorem frrChartN_ringHom_ext (ϖ : R) (n : ℕ) {S : Type*} [CommRing S] {f g : frrChart ϖ n →+* S}
    (hC : ∀ r, f (Ideal.Quotient.mk _ (C r)) = g (Ideal.Quotient.mk _ (C r)))
    (hx : f (Ideal.Quotient.mk _ (X 0)) = g (Ideal.Quotient.mk _ (X 0)))
    (hy : f (Ideal.Quotient.mk _ (X 1)) = g (Ideal.Quotient.mk _ (X 1))) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r; exact hC r
  · intro j; fin_cases j
    · exact hx
    · exact hy

theorem frr_blowup_aux_x {S : Type*} [CommRing S] (a b w : S) (h : b * w = 1) (k : ℕ) :
    w ^ (k + 2) * (a * b ^ 2) ^ (k + 1) = a ^ (k + 1) * b ^ k := by
  calc w ^ (k + 2) * (a * b ^ 2) ^ (k + 1) = a ^ (k + 1) * b ^ k * (b * w) ^ (k + 2) := by ring
    _ = _ := by rw [h, one_pow, mul_one]

theorem frr_blowup_aux_y {S : Type*} [CommRing S] (a b w : S) (h : b * w = 1) (m : ℕ) :
    w ^ m * (a * b ^ 2) ^ (m + 1) = a ^ (m + 1) * b ^ (m + 2) := by
  calc w ^ m * (a * b ^ 2) ^ (m + 1) = a ^ (m + 1) * b ^ (m + 2) * (b * w) ^ m := by ring
    _ = _ := by rw [h, one_pow, mul_one]

/-- **Compatibility of the transition with the resolution charts**: on the overlap, the `i`-th and the
`(i+1)`-st chart maps of `R[x,y]/(xy − ϖⁿ)` agree through `frrTrans` (`1 ≤ i < n`). -/
theorem frrTrans_blowup (ϖ : R) (n i : ℕ) (hi : 1 ≤ i) (hin : i + 1 ≤ n) :
    (algebraMap (frrChart ϖ 1) (frrChartAwayV ϖ)).comp (frrChartBlowup ϖ n i hi (by omega)) =
      (frrTrans ϖ).comp ((algebraMap (frrChart ϖ 1) (frrChartAwayU ϖ)).comp
        (frrChartBlowup ϖ n (i + 1) (by omega) hin)) := by
  apply frrChartN_ringHom_ext
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    rw [frrChartBlowup_C ϖ n i hi (by omega) r]
    rw [frrChartBlowup_C ϖ n (i + 1) (by omega) hin r, frrTrans_algebraMap ϖ, frrTransU,
      frrChartHom_C]
    exact (frrChart_away_algebraMap ϖ _ r).symm
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    rw [frrChartBlowup_x ϖ n i hi (by omega), frrChartBlowup_x ϖ n (i + 1) (by omega) hin,
        frrTrans_algebraMap ϖ, frrTransU]
    simp only [map_mul, map_pow, frrChartHom_u, frrChartHom_v, Nat.add_sub_cancel]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [Nat.add_sub_cancel]
    exact (frr_blowup_aux_x _ _ _ (IsLocalization.Away.mul_invSelf _) k).symm
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    rw [frrChartBlowup_y ϖ n i hi (by omega), frrChartBlowup_y ϖ n (i + 1) (by omega) hin,
        frrTrans_algebraMap ϖ, frrTransU]
    simp only [map_mul, map_pow, frrChartHom_u, frrChartHom_v]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hin
    have e1 : i + 1 + m - (i + 1) = m := by omega
    have e2 : i + 1 + m - i = m + 1 := by omega
    have e3 : m + 1 + 1 = m + 2 := rfl
    rw [e1, e2, e3]
    exact (frr_blowup_aux_y _ _ _ (IsLocalization.Away.mul_invSelf _) m).symm

end ArithCoh.Deligne.FRR
