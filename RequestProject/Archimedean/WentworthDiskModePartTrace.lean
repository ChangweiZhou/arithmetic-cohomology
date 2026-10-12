module

public import RequestProject.Archimedean.WentworthDiskModePartPolar
public import RequestProject.Archimedean.WentworthRoundDiskTraceGreen

set_option autoImplicit false

/-! Real and imaginary actual disk-mode traces reconstruct the full signed Fourier mode. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle MeasureTheory

/-- A real component of the actual complex Fourier mode, embedded back into complex scalars. -/
def modePartBoundaryMap (L : ℂ →L[ℝ] ℝ) (n : ℤ) : C(Angle, ℂ) where
  toFun θ := (L (fourier n θ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (L.continuous.comp (fourier n).continuous)

def modePartH (L : ℂ →L[ℝ] ℝ) (n : ℤ) : H :=
  ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (modePartBoundaryMap L n)

private theorem periodicTrace_eq_toLp (f : ℝ → ℝ) (hf : Continuous f)
    (hP : Function.Periodic f (2 * Real.pi)) (F : C(Angle, ℂ))
    (he : ∀ θ : ℝ, (f θ : ℂ) = F (θ : Angle)) :
    periodicTrace f hf hP = ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F := by
  have hmap : periodicTraceMap f hf hP = F := by
    apply DFunLike.coe_injective
    apply AddCircle.Ioc_ext (p := 2 * Real.pi) (0 : ℝ)
    intro θ hθ
    change periodicTraceMap f hf hP (θ : Angle) = F (θ : Angle)
    rw [periodicTraceMap_coe f hf hP θ (by simpa only [zero_add] using hθ)]
    exact he θ
  rw [periodicTrace, hmap]

/-- The actual disk polynomial component has exactly the genuine H boundary mode. -/
theorem roundDiskTrace_diskModePart (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b : ℝ) :
    roundDiskTrace (diskModePart L n (Real.exp b)) (diskModePart_contDiff L n (Real.exp b)) b =
      modePartH L n := by
  unfold roundDiskTrace boundaryTrace modePartH
  apply periodicTrace_eq_toLp
  intro θ
  change (logPullback (diskModePart L n (Real.exp b)) (b, θ) : ℂ) = _
  rw [diskModePart_boundary]
  rfl

/-- The actual disk normal trace has its geometric frequency/radius factor. -/
theorem roundDiskNormalTrace_diskModePart (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b : ℝ) :
    roundDiskNormalTrace (diskModePart L n (Real.exp b))
      (diskModePart_contDiff L n (Real.exp b)) b =
        (((frequency n / Real.exp b : ℝ) : ℂ)) • modePartH L n := by
  unfold roundDiskNormalTrace innerNormalTrace
  have he := periodicTrace_eq_toLp
    (innerNormal (logPullback (diskModePart L n (Real.exp b))) (Real.exp b))
    (innerNormal_continuous (contDiff_logPullback (diskModePart_contDiff L n (Real.exp b)))
      (Real.exp b) (Real.exp_ne_zero b))
    (innerNormal_periodic (contDiff_logPullback (diskModePart_contDiff L n (Real.exp b)))
      (logPullback_periodic (diskModePart L n (Real.exp b))) (Real.exp b) (Real.exp_ne_zero b))
    (-(((frequency n / Real.exp b : ℝ) : ℂ)) • modePartBoundaryMap L n) (by
      intro θ
      rw [innerNormal_diskModePart L n (Real.exp b) (Real.exp_pos b)]
      simp [modePartBoundaryMap, Complex.ofReal_mul])
  rw [he, map_smul]
  simp only [neg_smul, neg_neg, modePartH]

/-- Both real components together give the entire two-sided complex Fourier mode. -/
theorem modePartH_re_add_im (n : ℤ) :
    modePartH Complex.reCLM n + Complex.I • modePartH Complex.imCLM n = mode n := by
  have hm : modePartBoundaryMap Complex.reCLM n + Complex.I • modePartBoundaryMap Complex.imCLM n =
      (fourier n : C(Angle, ℂ)) := by
    ext θ
    change ((fourier n θ).re : ℂ) + Complex.I * ((fourier n θ).im : ℂ) = fourier n θ
    rw [mul_comm Complex.I (((fourier n θ).im) : ℂ)]
    exact Complex.re_add_im _
  unfold modePartH
  rw [← map_smul, ← map_add, hm]
  exact (congrFun (coe_fourierBasis (T := 2 * Real.pi)) n).symm

end ArithCoh.Archimedean.WentworthCollar
end
