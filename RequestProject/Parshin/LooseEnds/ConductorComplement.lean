import Mathlib.Tactic

/-!
# Different / reduced-node complement and the balanced Parshin defect

Formalizes §§3–4 of `PARSHIN_VERSION_RAMIFICATION_COMPLEMENT_2026-10-09.md`
(branch `codex/parshin-reduced-conductor-first-pass-20261009`) as exact
identities over abstract finite place data.  Nothing geometric is produced:
`m` (nodes per place), the ramification data `e, f, a` and the same-metric
Picard identity are inputs.

Above a rational prime `p`, a finite set of places `w` has ramification `e w`,
residue degree `f w`, different exponent `a w`, and `N = ∑ e w * f w`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.LooseEnds

variable {ι : Type*} (P : Finset ι) (e f a : ι → ℝ) (m logp : ℝ)

/-- Normalized reduced-node cost `(m/N) ∑ f_w log p`. -/
def reducedCost : ℝ := m / (∑ w ∈ P, e w * f w) * ∑ w ∈ P, f w * logp
/-- Normalized local different `(1/N) ∑ f_w a_w log p`. -/
def localDifferent : ℝ := (∑ w ∈ P, f w * a w * logp) / ∑ w ∈ P, e w * f w
/-- Normalized wild excess `(1/N) ∑ f_w (a_w - e_w + 1) log p`. -/
def wildExcess : ℝ := (∑ w ∈ P, f w * (a w - e w + 1) * logp) / ∑ w ∈ P, e w * f w

/-- (3.1) Ramification–conductor complement, exact. -/
theorem complement (hN : ∑ w ∈ P, e w * f w ≠ 0) :
    reducedCost P e f m logp + m * localDifferent P e f a logp =
      m * logp + m * wildExcess P e f a logp := by
  unfold reducedCost localDifferent wildExcess
  have hsplit : ∑ w ∈ P, f w * (a w - e w + 1) * logp =
      ∑ w ∈ P, f w * a w * logp - (∑ w ∈ P, e w * f w) * logp + ∑ w ∈ P, f w * logp := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [hsplit]
  generalize ∑ w ∈ P, e w * f w = N at hN ⊢
  generalize ∑ w ∈ P, f w * a w * logp = Sa
  generalize ∑ w ∈ P, f w * logp = Sf
  field_simp
  ring

theorem wildExcess_nonneg (hlog : 0 ≤ logp) (hf : ∀ w ∈ P, 0 ≤ f w)
    (ha : ∀ w ∈ P, e w - 1 ≤ a w) (hN : 0 < ∑ w ∈ P, e w * f w) :
    0 ≤ wildExcess P e f a logp := by
  unfold wildExcess
  refine div_nonneg (Finset.sum_nonneg fun w hw => ?_) hN.le
  exact mul_nonneg (mul_nonneg (hf w hw) (by linarith [ha w hw])) hlog

/-- Tame case: the wild excess vanishes and `R_p + m d_p = m log p`. -/
theorem complement_tame (hN : ∑ w ∈ P, e w * f w ≠ 0) (htame : ∀ w ∈ P, a w = e w - 1) :
    reducedCost P e f m logp + m * localDifferent P e f a logp = m * logp := by
  have h0 : wildExcess P e f a logp = 0 := by
    unfold wildExcess
    rw [Finset.sum_eq_zero fun w hw => by rw [htame w hw]; ring, zero_div]
  rw [complement P e f a m logp hN, h0, mul_zero, add_zero]

section Global
variable {κ : Type*} (B : Finset κ) (Rp dp Sp lp : κ → ℝ)

/-- (3.2) Summing the one-node complement over the bad primes. -/
theorem reduced_eq_rad (h : ∀ p ∈ B, Rp p + dp p = lp p + Sp p) :
    ∑ p ∈ B, Rp p = ∑ p ∈ B, lp p - ∑ p ∈ B, dp p + ∑ p ∈ B, Sp p := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p hp => by linarith [h p hp]

end Global

section Defect
variable {W D δ A logΔ logRad Rred dBad dOther Swild c1 c2 : ℝ}

/-- (4.1) Exact Parshin defect `W - c₁(R_red+δ) - 4c₂ d_L` on the Picard family,
given the same-metric thick identity `W = 3D + 3δ + A`, `D = log Δ / 6`, and (3.2). -/
theorem parshin_defect (hW : W = 3*D + 3*δ + A) (hD : D = logΔ/6)
    (hR : Rred = logRad - dBad + Swild) :
    W - c1*(Rred + δ) - 4*c2*(dBad + dOther) =
      A + (3 - c1)*δ + logΔ/2 - c1*logRad + (c1 - 4*c2)*dBad - c1*Swild - 4*c2*dOther := by
  subst hW hD hR; ring

/-- (4.2) Balanced coefficients `c₁ = 3`, `c₂ = 3/4`: the bad-prime discriminant cancels. -/
theorem parshin_defect_balanced (hW : W = 3*D + 3*δ + A) (hD : D = logΔ/6)
    (hR : Rred = logRad - dBad + Swild) :
    W - 3*(Rred + δ) - 4*(3/4)*(dBad + dOther) =
      A + logΔ/2 - 3*logRad - 3*Swild - 3*dOther := by
  rw [parshin_defect hW hD hR]; ring

/-- (4.3) Hence, with `A`, `d_other` bounded and tame bad places, the balanced
Parshin bound on the family is equivalent to `log Δ ≤ 6 log rad Δ + O(1)`. -/
theorem parshin_balanced_iff (hW : W = 3*D + 3*δ + A) (hD : D = logΔ/6)
    (hR : Rred = logRad - dBad + 0) (C : ℝ) :
    W - 3*(Rred + δ) - 3*(dBad + dOther) ≤ C ↔
      logΔ ≤ 6*logRad + 2*(C - A + 3*dOther) := by
  have := parshin_defect_balanced (dOther := dOther) hW hD hR
  constructor <;> intro h <;> linarith

end Defect

/-- Local barrier: at a prime with `v_p(Δ) = 6m`, no ramification (`e = 1`, `a = 0`)
and one reduced node, the balanced defect contribution is `(3m - 3) log p`,
unbounded in `m`.  No place-by-place estimate with fixed coefficients can absorb it. -/
theorem local_barrier (mm logp : ℝ) :
    (6*mm)/2*logp - 3*(1*logp) - 3*0 = (3*mm - 3)*logp := by ring

end ArithCoh.Parshin.LooseEnds
