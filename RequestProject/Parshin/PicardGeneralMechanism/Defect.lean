import RequestProject.Parshin.PicardDirectDeligneSection.CompactMetric
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardGeneralMechanism

/-- General integral/metric refinement is an explicit input, independent of
GRR classes. Ordinary Deligne degree, not admissible degree, is being compared. -/
theorem signed_defect (w i d delta logPsi c : ℝ)
    (hdegree : 3*w=4*i+d-logPsi+c) :
    w-3*(d+delta)=(4/3)*(i-2*d)-logPsi/3-3*delta+c/3 := by linarith

theorem critical_finite_cancellation (w i d delta logPsi c : ℝ)
    (hdegree : 3*w=4*i+d-logPsi+c) (hcritical : i=2*d) :
    w-3*(d+delta)=-logPsi/3-3*delta+c/3 := by
  rw [signed_defect _ _ _ _ _ _ hdegree,hcritical]
  ring

/-- Local smooth hyperelliptic contact obstructs the naive finite bound;
this does not assert a counterexample to a full arithmetic inequality. -/
theorem smooth_contact_obstruction (i d : ℝ) (hi : 0 < i) (hd : d=0) :
    ¬i ≤ 2*d := by rw [hd]; linarith

/-- A bound on the signed finite excess and a compact positive norm profile
combine to a conditional uniform arithmetic upper bound. -/
theorem uniform_signed_bound {ι : Type*} (N delta : ℝ → ℝ)
    (hN : ContinuousOn N (Set.Icc (0:ℝ) 1))
    (hp :  ∀ x ∈ Set.Icc (0:ℝ) 1,0 < N x)
    (hd : ContinuousOn delta (Set.Icc (0:ℝ) 1))
    (e w i d : ι → ℝ) (he :  ∀ a,e a ∈ Set.Icc (0:ℝ) 1) (B c : ℝ)
    (hfinite :  ∀ a,i a-2*d a ≤ B)
    (hdegree :  ∀ a,3*w a=4*i a+d a-Real.log (N (e a))+c) :
    ∃C:ℝ, ∀ a,w a-3*(d a+delta (e a)) ≤ (4/3)*B+C := by
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩)
    (PicardDirectDeligneSection.direct_profile_continuous N delta hN hp hd c)
  refine ⟨PicardDirectDeligneSection.directProfile N delta c x,fun a => ?_⟩
  have hm := hmax (he a)
  have hf := hfinite a
  rw [signed_defect _ _ _ _ _ _ (hdegree a)]
  dsimp [PicardDirectDeligneSection.directProfile] at hm ⊢
  linarith
end ArithCoh.Parshin.PicardGeneralMechanism
