module

public import RequestProject.Theta.Surface.WedgeIntegral
public import RequestProject.Theta.Surface.MarkingExistenceCharacters
public import RequestProject.Theta.Surface.PartitionIndependence

/-!
# L2(A) assembly: the area pairing through the cup product of dual character forms

For a ℤ-basis `b` of the loop-period group `Λ`, with dual characters `e*_r` realised by closed forms
`α_r` (`loopCharactersRealizable`), and `Q_rs = ∫_M α_r ∧ α_s` (`cupMatrix`):

1. `exact_of_zero_periods`: under the Hodge input, a closed form with zero loop periods is exact
   (de Rham injectivity).
2. `realPartForm_comb_exact`: `Re (f dz) − Σ_r Re b_r(f) α_r` is exact.
3. `im_formInner_eq_cup`: `Im ⟨f, g⟩ = Σ_{r,s} Q_rs Re b_r(f) Re b_s(g)`.
4. `isRealAreaMatrix_cupMatrix`: the real matrix `Q` is alternating and satisfies (β) and (α)
   (`IsRealAreaMatrix`, the real version of `IsAreaMatrix`). Hence `loopAreaIntegral_of_integral`:
   L2 follows once `Q` has integer entries (step L2(B)).
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory Matrix
open scoped Topology ContDiff ComplexConjugate
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-! ### Linear combinations of forms -/

namespace SmoothRealForm

/-- `a − Σ_r c_r α_r`. -/
def comb {n : ℕ} (a : SmoothRealForm S) (c : Fin n → ℝ) (α : Fin n → SmoothRealForm S) :
    SmoothRealForm S where
  coeff i z := a.coeff i z - ∑ r, c r • (α r).coeff i z
  smooth i := (a.smooth i).sub (ContDiffOn.sum fun r _ => ((α r).smooth i).const_smul (c r))
  cocycle i j z hz := by
    have h : ∀ r, (α r).coeff i z = ((α r).coeff j (transition S.chart i j z)).comp
        ((deriv (transition S.chart i j) z) • (1 : ℂ →L[ℝ] ℂ)) := fun r => (α r).cocycle i j z hz
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [h, a.cocycle i j z hz, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply]

theorem comb_coeff {n : ℕ} (a : SmoothRealForm S) (c : Fin n → ℝ) (α : Fin n → SmoothRealForm S)
    (i : S.ι) (z : ℂ) : (comb a c α).coeff i z = a.coeff i z - ∑ r, c r • (α r).coeff i z := rfl

theorem differentiableAt (β : SmoothRealForm S) {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target) :
    DifferentiableAt ℝ (β.coeff i) z :=
  ((β.smooth i).contDiffAt ((S.chart i).open_target.mem_nhds hz)).differentiableAt (by simp)

theorem comb_isClosedForm {n : ℕ} {a : SmoothRealForm S} (ha : a.IsClosedForm) (c : Fin n → ℝ)
    {α : Fin n → SmoothRealForm S} (hα : ∀ r, (α r).IsClosedForm) : (comb a c α).IsClosedForm := by
  intro i z hz v w
  have hd : HasFDerivAt (fun z => a.coeff i z - ∑ r, c r • (α r).coeff i z)
      (fderiv ℝ (a.coeff i) z - ∑ r, c r • fderiv ℝ ((α r).coeff i) z) z :=
    (a.differentiableAt hz).hasFDerivAt.sub (HasFDerivAt.fun_sum fun r _ =>
      ((α r).differentiableAt hz).hasFDerivAt.const_smul (c r))
  change fderiv ℝ (fun z => a.coeff i z - ∑ r, c r • (α r).coeff i z) z v w =
    fderiv ℝ (fun z => a.coeff i z - ∑ r, c r • (α r).coeff i z) z w v
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smul_apply, ha i z hz v w, fun r => hα r i z hz v w]

theorem segment_integrable (β : SmoothRealForm S) {i : S.ι} {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) :
    IntervalIntegrable (fun t => β.coeff i (γ t) (deriv γ t)) MeasureTheory.volume 0 1 :=
  ContinuousOn.intervalIntegrable ((((β.smooth i).continuousOn).comp
    hγ.continuous.continuousOn hmem).clm_apply (hγ.continuous_deriv le_rfl).continuousOn)

theorem chainPeriod_comb {n : ℕ} (a : SmoothRealForm S) (c : Fin n → ℝ)
    (α : Fin n → SmoothRealForm S) {m : ℕ} (C : ChartChain S m) :
    (comb a c α).chainPeriod C = a.chainPeriod C - ∑ r, c r * (α r).chainPeriod C := by
  unfold chainPeriod
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have ha := a.segment_integrable (C.smooth k) (C.mem k)
  have hα := fun r => (α r).segment_integrable (C.smooth k) (C.mem k)
  simp only [comb_coeff, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hB : IntervalIntegrable (fun t => ∑ r, c r * (α r).coeff (C.index k) (C.curve k t)
      (deriv (C.curve k) t)) MeasureTheory.volume 0 1 := by
    simpa [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun r _ => (hα r).const_mul (c r)
  rw [intervalIntegral.integral_sub ha hB,
    intervalIntegral.integral_finset_sum fun r _ => (hα r).const_mul (c r)]
  simp only [intervalIntegral.integral_const_mul]

end SmoothRealForm

theorem cw_sub_left (a a' b : ℂ →L[ℝ] ℝ) : cw (a - a') b = cw a b - cw a' b := by
  simp only [cw, ContinuousLinearMap.sub_apply]; ring

theorem formWedge_comb_left [CompactSpace M] {n : ℕ} (P : ChartPartition S) (a : SmoothRealForm S) (c : Fin n → ℝ)
    (α : Fin n → SmoothRealForm S) (X : SmoothRealForm S) :
    formWedge S P (SmoothRealForm.comb a c α) X =
      formWedge S P a X - ∑ r, c r * formWedge S P (α r) X := by
  letI := S.fintype
  unfold formWedge
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpt : ∀ z, P.toPartitionOfUnity i ((S.chart i).symm z) *
      cw ((SmoothRealForm.comb a c α).coeff i z) (X.coeff i z) =
      P.toPartitionOfUnity i ((S.chart i).symm z) * cw (a.coeff i z) (X.coeff i z) -
        ∑ r, c r * (P.toPartitionOfUnity i ((S.chart i).symm z) *
          cw ((α r).coeff i z) (X.coeff i z)) := by
    intro z
    rw [SmoothRealForm.comb_coeff, cw_sub_left, ← cw_sum_left]
    simp only [cw_smul_left, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  simp_rw [hpt]
  rw [integral_sub (integrableOn_wedge_density P a X i)
    (integrable_finset_sum _ fun r _ => (integrableOn_wedge_density P (α r) X i).const_mul (c r)),
    integral_finset_sum _ fun r _ => (integrableOn_wedge_density P (α r) X i).const_mul (c r)]
  simp only [integral_const_mul]

theorem formWedge_congr_left (P : ChartPartition S) {α α' : SmoothRealForm S} (X : SmoothRealForm S)
    (h : ∀ i, ∀ z ∈ (S.chart i).target, α.coeff i z = α'.coeff i z) :
    formWedge S P α X = formWedge S P α' X := by
  unfold formWedge
  refine Finset.sum_congr rfl fun i _ => ?_
  refine setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z hz => ?_
  simp only [h i z hz]

/-! ### Step 1: de Rham injectivity -/

theorem exact_of_zero_periods [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
    (hH : HodgeDecompositionExistsSmooth S) (β : SmoothRealForm S) (hβ : β.IsClosedForm)
    (h0 : ∀ γ : ChartLoop S, β.chainPeriod γ.chain = 0) :
    ∃ φ : M → ℝ, ∃ hφ : ChartSmooth S φ, ∀ i, ∀ z ∈ (S.chart i).target,
      β.coeff i z = (dForm φ hφ).coeff i z := by
  obtain ⟨f, φ, hφ⟩ := hH β hβ
  have hper : ∀ γ : ChartLoop S, (chainIntegral S γ f).re = 0 := fun γ => by
    rw [← h0 γ]
    exact (sub_eq_zero.1 (sum_period_sub_re_chainIntegral_eq_zero β.coeff
      (fun i => (β.smooth i).continuousOn) f φ hφ γ)).symm
  have hf0 := eq_zero_of_re_loopPeriods f hper
  have hd : ∀ i, ∀ z ∈ (S.chart i).target, HasFDerivAt (φ ∘ (S.chart i).symm) (β.coeff i z) z := by
    intro i z hz
    have := hφ i z hz
    rwa [hf0, show ((0 : holForms S) : S.ι → ℂ → ℂ) i z = 0 from rfl, map_zero, sub_zero] at this
  have hsm : ChartSmooth S φ := fun i => by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen (S.chart i).open_target]
    refine ⟨fun z hz => (hd i z hz).differentiableAt.differentiableWithinAt, ?_⟩
    exact (β.smooth i).congr fun z hz => (hd i z hz).fderiv
  exact ⟨φ, hsm, fun i z hz => (hd i z hz).fderiv.symm⟩

/-! ### Steps 2–3: the cup matrix -/

section Cup

variable [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ (loopPeriods S))

/-- The dual characters of a ℤ-basis of `Λ`. -/
def dualChar (r : Fin n) : loopPeriods S →+ ℝ :=
  (Int.castAddHom ℝ).comp (b.coord r).toAddMonoidHom

/-- Closed forms realising the dual characters. -/
def dualForm (r : Fin n) : SmoothRealForm S :=
  (loopCharactersRealizable (dualChar b r)).choose

theorem dualForm_isClosedForm (r : Fin n) : (dualForm b r).IsClosedForm :=
  (loopCharactersRealizable (dualChar b r)).choose_spec.1

theorem dualForm_chainPeriod (r : Fin n) (γ : ChartLoop S) :
    (dualForm b r).chainPeriod γ.chain =
      (b.repr ⟨chainIntegral S γ, chainIntegral_mem_loopPeriods γ⟩ r : ℝ) :=
  (loopCharactersRealizable (dualChar b r)).choose_spec.2 γ

/-- `λ(f) = Σ_r e*_r(λ) b_r(f)`. -/
theorem loopPeriod_expand (l : loopPeriods S) (f : holForms S) :
    (l : holForms S →ₗ[ℂ] ℂ) f = ∑ r, (b.repr l r : ℂ) * (b r : holForms S →ₗ[ℂ] ℂ) f := by
  conv_lhs => rw [← b.sum_repr l]
  rw [AddSubgroup.val_finset_sum]
  simp only [LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [AddSubgroup.coe_zsmul, LinearMap.smul_apply, zsmul_eq_mul]

/-- **Step 2**: `Re (f dz) − Σ_r Re b_r(f) α_r` is exact. -/
theorem realPartForm_comb_exact (hH : HodgeDecompositionExistsSmooth S) (f : holForms S) :
    ∃ φ : M → ℝ, ∃ hφ : ChartSmooth S φ, ∀ i, ∀ z ∈ (S.chart i).target,
      (SmoothRealForm.comb (realPartForm f).toSmooth
        (fun r => ((b r : holForms S →ₗ[ℂ] ℂ) f).re) (dualForm b)).coeff i z =
      (dForm φ hφ).coeff i z := by
  refine exact_of_zero_periods hH _ (SmoothRealForm.comb_isClosedForm
    (RealForm.isClosedForm_toSmooth (realPartForm_isClosedForm f)) _ (dualForm_isClosedForm b))
    fun γ => ?_
  rw [SmoothRealForm.chainPeriod_comb, RealForm.chainPeriod_toSmooth, chainPeriod_realPartForm]
  simp only [dualForm_chainPeriod]
  have h := loopPeriod_expand b ⟨chainIntegral S γ, chainIntegral_mem_loopPeriods γ⟩ f
  change (chainIntegral S γ f).re - _ = 0
  rw [h, Complex.re_sum]
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- `∫ Re (f dz) ∧ X = Σ_r Re b_r(f) ∫ α_r ∧ X` for closed `X`. -/
theorem formWedge_realPartForm_expand (hH : HodgeDecompositionExistsSmooth S)
    (P : SmoothChartPartition S) (f : holForms S) (X : SmoothRealForm S) (hX : X.IsClosedForm) :
    formWedge S P.toChartPartition (realPartForm f).toSmooth X =
      ∑ r, ((b r : holForms S →ₗ[ℂ] ℂ) f).re * formWedge S P.toChartPartition (dualForm b r) X := by
  obtain ⟨φ, hφ, hex⟩ := realPartForm_comb_exact b hH f
  have h1 := formWedge_comb_left P.toChartPartition (realPartForm f).toSmooth
    (fun r => ((b r : holForms S →ₗ[ℂ] ℂ) f).re) (dualForm b) X
  rw [formWedge_congr_left _ X hex, formWedge_dForm_eq_zero P hφ X hX] at h1
  linarith

/-- The cup matrix `Q_rs = ∫ α_r ∧ α_s`. -/
def cupMatrix (P : ChartPartition S) : Matrix (Fin n) (Fin n) ℝ :=
  fun r s => formWedge S P (dualForm b r) (dualForm b s)

theorem cupMatrix_antisymm (P : ChartPartition S) : (cupMatrix b P)ᵀ = -cupMatrix b P := by
  ext r s
  simp only [transpose_apply, neg_apply, cupMatrix]
  exact formWedge_antisymm P _ _

/-- **Step 3**: `Im ⟨f, g⟩ = Σ Q_rs Re b_r(f) Re b_s(g)`. -/
theorem im_formInner_eq_cup (hH : HodgeDecompositionExistsSmooth S) (P : SmoothChartPartition S)
    (f g : holForms S) :
    (formInner S P.toChartPartition f g).im = ∑ r, ∑ s, cupMatrix b P.toChartPartition r s *
      ((b r : holForms S →ₗ[ℂ] ℂ) f).re * ((b s : holForms S →ₗ[ℂ] ℂ) g).re := by
  have hg := RealForm.isClosedForm_toSmooth (realPartForm_isClosedForm g)
  rw [← formWedge_realPartForm, formWedge_realPartForm_expand b hH P f _ hg]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [formWedge_antisymm, formWedge_realPartForm_expand b hH P g _ (dualForm_isClosedForm b r),
    mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := congrFun (congrFun (cupMatrix_antisymm b P.toChartPartition) r) s
  simp only [transpose_apply, neg_apply] at this
  change _ = cupMatrix b P.toChartPartition r s * _ * _
  rw [show formWedge S P.toChartPartition (dualForm b s) (dualForm b r) =
    cupMatrix b P.toChartPartition s r from rfl, this]
  ring

end Cup

/-! ### Step 4: the real area matrix -/

/-- The real version of `IsAreaMatrix`. -/
def IsRealAreaMatrix {ι : Type*} [Fintype ι] (b : ι → holForms S →ₗ[ℂ] ℂ) (K : Matrix ι ι ℝ) :
    Prop :=
  (∀ (Q : ChartPartition S) (f g : holForms S), formInner S Q f g =
    (I / 2) * ((fun r => b r f) ⬝ᵥ (K.map ((↑) : ℝ → ℂ) *ᵥ fun s => conj (b s g)))) ∧
  ∀ f g : holForms S, (fun r => b r f) ⬝ᵥ (K.map ((↑) : ℝ → ℂ) *ᵥ fun s => b s g) = 0

theorem formInner_smul_left (P : ChartPartition S) (c : ℂ) (f g : holForms S) :
    formInner S P (c • f) g = c * formInner S P f g := by
  letI := S.fintype
  unfold formInner
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change _ * (c * f.1 i z) * _ = c * (_ * f.1 i z * _)
  ring

theorem formInner_smul_right (P : ChartPartition S) (c : ℂ) (f g : holForms S) :
    formInner S P f (c • g) = conj c * formInner S P f g := by
  letI := S.fintype
  unfold formInner
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change _ * _ * conj (c * g.1 i z) = conj c * (_ * _ * conj (g.1 i z))
  rw [map_mul]
  ring

/-- **Algebra of step 4**: an alternating real matrix computing `Im ⟨·,·⟩` from the real parts of
the periods is a real area matrix. -/
theorem isRealAreaMatrix_of_im [CompactSpace M] [T2Space M] {n : ℕ}
    (b : Fin n → holForms S →ₗ[ℂ] ℂ) (Q : Matrix (Fin n) (Fin n) ℝ) (P : ChartPartition S)
    (hIm : ∀ f g, (formInner S P f g).im =
      ∑ r, ∑ s, Q r s * (b r f).re * (b s g).re) :
    IsRealAreaMatrix b Q := by
  -- `⟨f, g⟩ = i Σ Q x Re y`
  have hfull : ∀ f g, formInner S P f g =
      I * ∑ r, ∑ s, (Q r s : ℂ) * b r f * ((b s g).re : ℂ) := by
    intro f g
    have h1 := hIm f g
    have h2 := hIm (I • f) g
    rw [formInner_smul_left] at h2
    simp only [map_smul] at h2
    simp only [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_add, Complex.mul_re, sub_zero, zero_sub] at h2
    apply Complex.ext
    · rw [h2]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        Complex.re_sum, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, add_zero, zero_add]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    · rw [h1]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
        Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      try (refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring)
  have halpha : ∀ f g, ∑ r, ∑ s, (Q r s : ℂ) * b r f * b s g = 0 := by
    intro f g
    have h3 := hfull f (I • g)
    rw [formInner_smul_right, hfull f g] at h3
    simp only [map_smul] at h3
    simp only [smul_eq_mul, conj_I] at h3
    have h4 : ∀ r s, (Q r s : ℂ) * b r f * (((I * b s g).re : ℝ) : ℂ) =
        -((Q r s : ℂ) * b r f * (((b s g).im : ℝ) : ℂ)) := fun r s => by
      simp [Complex.mul_re]
    simp only [h4, Finset.sum_neg_distrib, mul_neg] at h3
    have h5 : ∑ r, ∑ s, (Q r s : ℂ) * b r f * b s g = ∑ r, ∑ s, (Q r s : ℂ) * b r f *
        (((b s g).re : ℂ) + ((b s g).im : ℂ) * I) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.re_add_im]
    rw [h5]
    simp only [mul_add, Finset.sum_add_distrib]
    have h6 : ∑ r, ∑ s, (Q r s : ℂ) * b r f * (((b s g).im : ℂ) * I) =
        I * ∑ r, ∑ s, (Q r s : ℂ) * b r f * ((b s g).im : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [h6]
    have h7 : (-I) * (I * ∑ r, ∑ s, (Q r s : ℂ) * b r f * ((b s g).re : ℂ)) =
        ∑ r, ∑ s, (Q r s : ℂ) * b r f * ((b s g).re : ℂ) := by
      rw [← mul_assoc, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_mul]
    rw [h7] at h3
    linear_combination h3
  have hdot : ∀ (x y : Fin n → ℂ), x ⬝ᵥ (Q.map ((↑) : ℝ → ℂ) *ᵥ y) =
      ∑ r, ∑ s, (Q r s : ℂ) * x r * y s := by
    intro x y
    simp only [dotProduct, mulVec, map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  refine ⟨fun P' f g => ?_, fun f g => by rw [hdot]; exact halpha f g⟩
  rw [formInner_indep S P' P f g, hfull f g, hdot]
  -- `Re y = (y + conj y)/2` and (α)
  have h8 : ∀ r s, (Q r s : ℂ) * b r f * ((b s g).re : ℂ) =
      (Q r s : ℂ) * b r f * b s g / 2 + (Q r s : ℂ) * b r f * conj (b s g) / 2 := by
    intro r s
    rw [Complex.re_eq_add_conj]
    ring
  simp only [h8, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [halpha f g, zero_div, zero_add]
  ring

/-- **L2(A)**: for every ℤ-basis of `Λ`, the cup matrix of the dual character forms is a real
alternating area matrix. -/
theorem isRealAreaMatrix_cupMatrix [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
    (hH : HodgeDecompositionExistsSmooth S) {n : ℕ} (b : Module.Basis (Fin n) ℤ (loopPeriods S))
    (P : SmoothChartPartition S) :
    (cupMatrix b P.toChartPartition)ᵀ = -cupMatrix b P.toChartPartition ∧
      IsRealAreaMatrix (fun r => (b r : holForms S →ₗ[ℂ] ℂ)) (cupMatrix b P.toChartPartition) :=
  ⟨cupMatrix_antisymm b _, isRealAreaMatrix_of_im _ _ P.toChartPartition
    (im_formInner_eq_cup b hH P)⟩

/-- **L2 from integrality**: if for every ℤ-basis the cup matrix, computed with *some* smooth chart
partition, has integer entries, L2 holds. -/
theorem loopAreaIntegral_of_integral [CompactSpace M] [T2Space M] [PreconnectedSpace M]
    [Nonempty M] (hH : HodgeDecompositionExistsSmooth S)
    (hint : ∀ b : Module.Basis (Fin (2 * genus S)) ℤ (loopPeriods S),
      ∃ (P : SmoothChartPartition S) (K : Matrix (Fin (2 * genus S)) (Fin (2 * genus S)) ℤ),
        K.map ((↑) : ℤ → ℝ) = cupMatrix b P.toChartPartition) :
    LoopAreaIntegral S := by
  intro b
  obtain ⟨P, K, hK⟩ := hint b
  obtain ⟨hanti, hβ, hα⟩ := isRealAreaMatrix_cupMatrix hH b P
  have hcast : ∀ r s, ((K r s : ℝ) : ℂ) = ((K r s : ℤ) : ℂ) := fun r s => by push_cast; rfl
  have hmap : (cupMatrix b P.toChartPartition).map ((↑) : ℝ → ℂ) = K.map (Int.castRingHom ℂ) := by
    ext r s
    rw [← hK]
    simp
  refine ⟨K, ?_, ?_, ?_⟩
  · have h1 : (Kᵀ).map ((↑) : ℤ → ℝ) = (-K).map ((↑) : ℤ → ℝ) := by
      rw [Matrix.transpose_map, hK, hanti, ← hK]
      ext r s
      simp
    exact Matrix.map_injective Int.cast_injective h1
  · intro Q f g
    rw [hβ Q f g, hmap]
  · intro f g
    rw [← hα f g, hmap]

section XSigma

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1
    (ArithCoh.Archimedean.genericFibreMap C)}
  {P : ArithCoh.Archimedean.ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}

local instance areaXSigmaTopology :
    TopologicalSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPointTopology C σ
local instance areaXSigmaCompact : CompactSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPoint_compactSpace C σ
local instance areaXSigmaT2 : T2Space (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPoint_t2Space C σ

/-- **L2(A) on `X_σ`**: the cup matrix of every ℤ-basis of `Λ` is a real alternating area matrix. -/
theorem isRealAreaMatrix_cupMatrix_xSigma
    [Nonempty (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    (hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ)) {n : ℕ}
    (b : Module.Basis (Fin n) ℤ
      (loopPeriods (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P)))
    (Pq : SmoothChartPartition (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P)) :
    (cupMatrix b Pq.toChartPartition)ᵀ = -cupMatrix b Pq.toChartPartition ∧
      IsRealAreaMatrix (fun r => (b r : holForms
        (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P) →ₗ[ℂ] ℂ))
        (cupMatrix b Pq.toChartPartition) := isRealAreaMatrix_cupMatrix (hodgeDecompositionExistsSmooth_xSigma hConnected) b Pq

end XSigma

end ArithCoh.Theta
