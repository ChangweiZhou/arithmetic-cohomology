import RequestProject.Parshin.PicardDelignePetri.CompactFamily
import Mathlib.Analysis.Calculus.Taylor

/-! A calculus producer for the source's even C² quadratic convergence.
The actual intrinsic metric profile's evenness/regularity remain hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardDelignePetri

lemma even_derivative_zero (f : ℝ → ℝ) (hd : DifferentiableAt ℝ f 0)
    (he : ∀ x,f (-x)=f x) : deriv f 0=0 := by
  have hn : HasDerivAt (fun x => f (-x)) (-deriv f 0) 0 := by
    have hd' : HasDerivAt f (deriv f 0) (-(0:ℝ)) := by simpa using hd.hasDerivAt
    convert hd'.comp 0 ((hasDerivAt_id (0:ℝ)).neg) using 1 <;> simp
  rw [show (fun x => f (-x))=f from funext he] at hn
  have h := hn.unique hd.hasDerivAt
  linarith

/-- Taylor's theorem and compactness produce a uniform quadratic remainder
bound for an even C² real function. -/
theorem even_quadratic_bound (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (he : ∀ x,f (-x)=f x) :
    ∃ K : ℝ,0≤K ∧ ∀ x∈Set.Icc (0:ℝ) 1, |f x-f 0|≤K*x^2 := by
  have hd : deriv f 0=0 := even_derivative_zero f (hf.differentiable (by norm_num) 0) he
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩)
    (hf.continuous_iteratedDeriv' 2).abs.continuousOn
  refine ⟨|iteratedDeriv 2 f z|/2,by positivity,fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · simp
  have hTaylor := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) hpos
    (hf.contDiffOn : ContDiffOn ℝ (1+1) f (Set.Icc 0 x))
  obtain ⟨y,hy,hyEq⟩ := hTaylor
  have hc : iteratedDerivWithin 1 f (Set.Icc 0 x) 0=deriv f 0 := by
    simpa only [iteratedDeriv_one] using iteratedDerivWithin_eq_iteratedDeriv (n:=1) (uniqueDiffOn_Icc hpos)
      (hf.of_le (by norm_num : (1:WithTop ℕ∞)≤2)).contDiffAt
      (show (0:ℝ)∈Set.Icc 0 x from ⟨le_rfl,hpos.le⟩)
  have ht : taylorWithinEval f 1 (Set.Icc 0 x) 0 x=f 0 := by
    simp [taylor_within_apply,Finset.sum_range_succ,hc,hd]
  rw [ht] at hyEq
  have hbound := hm (show y∈Set.Icc (0:ℝ) 1 from ⟨hy.1.le,hy.2.le.trans hx.2⟩)
  rw [hyEq]
  simp only [Nat.reduceAdd,Nat.factorial, Nat.cast_ofNat,sub_zero,abs_div,abs_mul,
    abs_of_nonneg (sq_nonneg x),abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_le_mul_of_nonneg_right hbound (sq_nonneg x)]

/-- Conversion of the parameter-square rate into the source's t^(-3/2). -/
theorem parameter_square {t : ℝ} (ht : 0≤t) :
    (familyParameter t)^2=t^(-(3/2:ℝ)) := by
  unfold familyParameter
  rw [←Real.rpow_mul_natCast ht]
  norm_num

theorem even_parameter_rate (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (he : ∀ x,f (-x)=f x) :
    ∃ K : ℝ,0≤K ∧ ∀ t : ℝ,1≤t → |f (familyParameter t)-f 0|≤K*t^(-(3/2:ℝ)) := by
  obtain ⟨K,hK,hbound⟩ := even_quadratic_bound f hf he
  refine ⟨K,hK,fun t ht => ?_⟩
  simpa only [parameter_square (by linarith : 0≤t)] using hbound _ (parameter_mem ht)

end ArithCoh.Parshin.PicardDelignePetri
