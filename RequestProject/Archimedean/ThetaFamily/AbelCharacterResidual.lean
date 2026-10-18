module

public import RequestProject.Archimedean.ThetaFamily.AbelCharacterDolbeault
public import RequestProject.Archimedean.ThetaFamily.AbelUnitScalarCoordinates
public import RequestProject.Archimedean.ThetaFamily.AbelLocallyHarmonicMaximum

/-! Actual scalar holomorphic residuals of a zero character class. The unit
coefficient is divided out only using its proved nonvanishing. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelCharacterResidualTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- Each actual holomorphic line residual has an analytic scalar quotient on
its whole outer disk, with the original real potential as real summand. -/
theorem abelCharacterResidual_analytic (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤)
    (i : ↥D.disks)
    (hi : ComplexFibreOpenLineZeroHolomorphic C σ hSmooth O (D.opens C σ hSmooth i)
      (abelCharacterPrimitive C σ hSmooth D p χ i -
        complexFibreOpenLineZeroRestrict C σ hSmooth O le_top s)) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball i.val.outer.center i.val.outer.radius) ∧
      ∀ z (hz : z ∈ ball i.val.outer.center i.val.outer.radius),
        ∀ hq : (φ i.val.outer.chart).symm z ∈ D.opens C σ hSmooth i,
        f z = (abelCharacterRealPotential C σ hSmooth D p χ i
          ⟨(φ i.val.outer.chart).symm z, hq⟩ : ℂ) -
            abelUnitSectionScalar C σ hSmooth s ((φ i.val.outer.chart).symm z) := by
  let a := i.val.outer.chart
  let B := ball i.val.outer.center i.val.outer.radius
  have hb (z : ℂ) (hz : z ∈ B) :
      z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O (D.opens C σ hSmooth i) a).target := by
    refine ⟨i.val.outer.subordinate hz, ?_⟩
    refine ⟨(φ a).map_target (i.val.outer.subordinate hz), ?_⟩
    change (φ a) ((φ a).symm z) ∈ B
    rw [(φ a).right_inv (i.val.outer.subordinate hz)]
    exact hz
  obtain ⟨R, hR, hRep⟩ := hi a
  let u := complexFibreCanonicalUnitCoefficient C σ hSmooth a
  refine ⟨fun z => R z / u z, ?_, ?_⟩
  · exact (hR.mono hb).div
      ((complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth a).mono
        i.val.outer.subordinate)
      (fun z hz => complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth a z
        (i.val.outer.subordinate hz))
  · intro z hz hq
    have hval := hRep ⟨z, hb z hz⟩
    change R z = (abelCharacterPrimitive C σ hSmooth D p χ i).val a ⟨z, hb z hz⟩ -
      s.val a ⟨z, (i.val.outer.subordinate hz), trivial⟩ at hval
    rw [abelCharacterPrimitive_coefficient, abelUnitSectionScalar_coefficient] at hval
    change R z / u z = _
    have hval' : R z = u z *
        ((abelCharacterRealPotential C σ hSmooth D p χ i
          ⟨(φ a).symm z, hq⟩ : ℂ) - abelUnitSectionScalar C σ hSmooth s ((φ a).symm z)) :=
      hval.trans (mul_sub _ _ _).symm
    rw [hval']
    exact mul_div_cancel_left₀ _ (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth a z
      (i.val.outer.subordinate hz))

/-- The imaginary scalar part of the derived global primitive is constant.
Its local harmonic representations are constructed from the actual residuals. -/
theorem abelCharacterResidual_im_eq (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤)
    (hr : ∀ i : ↥D.disks, ComplexFibreOpenLineZeroHolomorphic C σ hSmooth O
      (D.opens C σ hSmooth i)
      (abelCharacterPrimitive C σ hSmooth D p χ i -
        complexFibreOpenLineZeroRestrict C σ hSmooth O le_top s))
    (q : ComplexRationalPoint C σ) :
    (abelUnitSectionScalar C σ hSmooth s q).im =
      (abelUnitSectionScalar C σ hSmooth s p).im := by
  apply abelLocallyHarmonic_eq_base C σ hSmooth
    (fun x => (abelUnitSectionScalar C σ hSmooth s x).im)
    (Complex.continuous_im.comp (abelUnitSectionScalar_continuous C σ hSmooth s)) ?_ p q
  intro y
  obtain ⟨E, hE, hy⟩ := D.inner_cover y
  let i : ↥D.disks := ⟨E, hE⟩
  have hy' : y ∈ E.outer.domain C σ hSmooth :=
    E.core_subset_outer C σ hSmooth (E.inner_subset_core C σ hSmooth hy)
  obtain ⟨f, hf, he⟩ := abelCharacterResidual_analytic C σ hSmooth D p χ s i (hr i)
  refine ⟨E.outer, hy', fun z => Complex.I * f z, analyticOnNhd_const.mul hf, ?_⟩
  intro z hz
  have hq : (φ E.outer.chart).symm z ∈ D.opens C σ hSmooth i := by
    refine ⟨(φ E.outer.chart).map_target (E.outer.subordinate hz), ?_⟩
    change (φ E.outer.chart) ((φ E.outer.chart).symm z) ∈ ball E.outer.center E.outer.radius
    rw [(φ E.outer.chart).right_inv (E.outer.subordinate hz)]
    exact hz
  rw [Complex.I_mul_re, he z hz hq, Complex.sub_im, Complex.ofReal_im]
  ring

/-- The scalar holomorphic residual is constant on each actual covering disk. -/
theorem abelCharacterResidual_eq_constant (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤)
    (hr : ∀ i : ↥D.disks, ComplexFibreOpenLineZeroHolomorphic C σ hSmooth O
      (D.opens C σ hSmooth i)
      (abelCharacterPrimitive C σ hSmooth D p χ i -
        complexFibreOpenLineZeroRestrict C σ hSmooth O le_top s))
    (i : ↥D.disks) :
    ∃ c : ℂ, ∀ q : D.opens C σ hSmooth i,
      (abelCharacterRealPotential C σ hSmooth D p χ i q : ℂ) -
        abelUnitSectionScalar C σ hSmooth s q.val = c := by
  let B := ball i.val.outer.center i.val.outer.radius
  let a := i.val.outer.chart
  obtain ⟨f, hf, he⟩ := abelCharacterResidual_analytic C σ hSmooth D p χ s i (hr i)
  have hq (z : ℂ) (hz : z ∈ B) : (φ a).symm z ∈ D.opens C σ hSmooth i := by
    refine ⟨(φ a).map_target (i.val.outer.subordinate hz), ?_⟩
    change (φ a) ((φ a).symm z) ∈ B
    rw [(φ a).right_inv (i.val.outer.subordinate hz)]
    exact hz
  have him (z : ℂ) (hz : z ∈ B) :
      (f z).im = -(abelUnitSectionScalar C σ hSmooth s p).im := by
    rw [he z hz (hq z hz), Complex.sub_im, Complex.ofReal_im, zero_sub]
    exact congrArg Neg.neg (abelCharacterResidual_im_eq C σ hSmooth D p χ s hr _)
  have hd : B.EqOn (deriv f) 0 := by
    intro z hz
    have hm : IsMaxOn (fun w => (Complex.I * f w).re) B z := by
      intro w hw
      change (Complex.I * f w).re ≤ (Complex.I * f z).re
      rw [Complex.I_mul_re, Complex.I_mul_re, him w hw, him z hz]
    have hzero := derivative_eq_zero_of_realPart_isMaxOn
      (hf.differentiableOn.const_mul Complex.I) hz hm
      (((hf z hz).differentiableAt.hasDerivAt).const_mul Complex.I)
    exact (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
  refine ⟨f i.val.outer.center, ?_⟩
  intro q
  have hz : (φ a) q.val ∈ B := q.property.2
  have heq := he ((φ a) q.val) hz (hq _ hz)
  have heq' : f ((φ a) q.val) =
      (abelCharacterRealPotential C σ hSmooth D p χ i q : ℂ) -
        abelUnitSectionScalar C σ hSmooth s q.val := by
    simpa only [a, (φ i.val.outer.chart).left_inv q.property.1] using heq
  exact heq'.symm.trans (isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball _ _).isPreconnected hf.differentiableOn hd hz
      (mem_ball_self i.val.outer.positive))

end ArithCoh.Archimedean.ThetaFamily
