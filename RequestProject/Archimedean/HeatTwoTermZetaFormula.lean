module

public import RequestProject.Archimedean.HeatTwoTermMellinRemainder
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A concrete regularized zeta formula with its finite cutoff powers.
The reciprocal Gamma function is entire, so normalization by Gamma(s+1)
removes the apparent singularity at zero. The value at zero and the residue
at one are derived from this actual formula, not supplied as record fields.
Identification with the positive Dirichlet series is a separate Mellin
interchange step. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ArithCoh.Archimedean.HeatZetaBridge

variable {ι : Type*} {eigenvalue : ι → ℝ}

def twoTermMellinZeta (eigenvalue : ι → ℝ) (E : TwoTermExpansion eigenvalue)
    (a : ℝ) (s : ℂ) : ℂ :=
  (s * mellin (twoTermHeatRemainder eigenvalue E a) s +
    (a : ℂ) ^ s * ((E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) : ℂ) +
    (E.leading : ℂ) * s * (a : ℂ) ^ (s - 1) / (s - 1)) *
      (Complex.Gamma (s + 1))⁻¹

theorem twoTermMellinZeta_zero (E : TwoTermExpansion eigenvalue) (a : ℝ) :
    twoTermMellinZeta eigenvalue E a 0 =
      ((E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) : ℂ) := by
  simp [twoTermMellinZeta, Complex.Gamma_one]

private theorem differentiable_invGamma_add_one :
    Differentiable ℂ (fun s : ℂ => (Complex.Gamma (s + 1))⁻¹) := by
  have hshift : Differentiable ℂ (fun s : ℂ => s + 1) :=
    differentiable_id.add_const (1 : ℂ)
  exact Complex.differentiable_one_div_Gamma.comp hshift

theorem SpectralControl.twoTermMellinZeta_differentiableAt
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) {s : ℂ}
    (hs : -E.exponent < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (twoTermMellinZeta eigenvalue E a) s := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hR := S.twoTermHeatRemainder_mellin_differentiableAt E ha haE hs
  have hp : DifferentiableAt ℂ (fun w : ℂ => (a : ℂ) ^ w) s :=
    differentiableAt_id.const_cpow (Or.inl ha0)
  have hp' : DifferentiableAt ℂ (fun w : ℂ => (a : ℂ) ^ (w - 1)) s :=
    (differentiableAt_id.sub_const 1).const_cpow (Or.inl ha0)
  have hlead : DifferentiableAt ℂ
      (fun w : ℂ => (E.leading : ℂ) * w * (a : ℂ) ^ (w - 1) / (w - 1)) s :=
    ((differentiableAt_id.const_mul (E.leading : ℂ)).mul hp').div
      (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs1)
  have hΓ : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma (w + 1))⁻¹) s :=
    differentiable_invGamma_add_one s
  exact (((differentiableAt_id.mul hR).add (hp.mul_const _)).add hlead).mul hΓ

theorem SpectralControl.twoTermMellinZeta_differentiable_zero
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) :
    DifferentiableAt ℂ (twoTermMellinZeta eigenvalue E a) 0 := by
  apply S.twoTermMellinZeta_differentiableAt E ha haE
  · simpa only [Complex.zero_re, neg_lt_zero] using E.exponent_pos
  · norm_num

theorem SpectralControl.twoTermMellinZeta_pole_one
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) :
    Tendsto (fun s : ℂ => (s - 1) * twoTermMellinZeta eigenvalue E a s)
      (𝓝[≠] 1) (𝓝 (E.leading : ℂ)) := by
  let R := mellin (twoTermHeatRemainder eigenvalue E a)
  let B : ℂ := ((E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) : ℂ)
  let P : ℂ → ℂ := fun s =>
    ((s - 1) * (s * R s + (a : ℂ) ^ s * B) + (E.leading : ℂ) * s * (a : ℂ) ^ (s - 1)) *
      (Complex.Gamma (s + 1))⁻¹
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hR : DifferentiableAt ℂ R 1 :=
    S.twoTermHeatRemainder_mellin_differentiableAt E ha haE
      (by have he := E.exponent_pos; norm_num; linarith)
  have hp : DifferentiableAt ℂ (fun s : ℂ => (a : ℂ) ^ s) 1 :=
    differentiableAt_id.const_cpow (Or.inl ha0)
  have hp' : DifferentiableAt ℂ (fun s : ℂ => (a : ℂ) ^ (s - 1)) 1 :=
    (differentiableAt_id.sub_const 1).const_cpow (Or.inl ha0)
  have hΓ : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (s + 1))⁻¹) 1 :=
    differentiable_invGamma_add_one 1
  have hP : ContinuousAt P 1 :=
    ((((differentiableAt_id.sub_const 1).mul
      ((differentiableAt_id.mul hR).add (hp.mul_const B))).add
      ((differentiableAt_id.const_mul (E.leading : ℂ)).mul hp')).mul hΓ).continuousAt
  have hΓ2 : Complex.Gamma ((1 : ℂ) + 1) = 1 := by
    simpa using Complex.Gamma_nat_eq_factorial 1
  have hP1 : P 1 = (E.leading : ℂ) := by
    simp only [P, sub_self, zero_mul, zero_add, mul_one, Complex.cpow_zero, hΓ2, inv_one]
  have hlim : Tendsto P (𝓝[≠] 1) (𝓝 (E.leading : ℂ)) := by
    rw [← hP1]
    exact hP.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun s : ℂ => (s - 1) * twoTermMellinZeta eigenvalue E a s) =ᶠ[𝓝[≠] 1] P := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s ≠ 1 := by simpa only [mem_compl_iff, mem_singleton_iff] using hs
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    dsimp only [twoTermMellinZeta, P, R, B]
    rw [← mul_assoc]
    congr 1
    field_simp [hne] <;> ring
  exact (tendsto_congr' heq).2 hlim

end ArithCoh.Archimedean.HeatZetaBridge
