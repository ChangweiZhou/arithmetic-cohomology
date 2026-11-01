module

public import RequestProject.Theta.Support.ThetaModularMarking
public import RequestProject.Theta.Analytic.PoissonMulti
public import RequestProject.Theta.Analytic.ThetaMetricIntegral
public import RequestProject.Theta.Analytic.ThetaInversionReal

/-!
# `jacMeasure` is the Haar probability measure (marking independence of `‖θ‖`, layer L)

* `circleToJac`, `jacTorus Ω : (ℝ/ℤ)^ι × (ℝ/ℤ)^ι →+ Jac Ω`, `[x, t] ↦ [x + Ωt]`, continuous and
  onto;
* **`jacMeasure_eq_map`**: `jacMeasure Ω` is the image of the Haar probability measure of the
  torus, hence (**`isAddHaarMeasure_jacMeasure`**) a Haar probability measure on `Jac Ω`;
* **`map_jacMap_jacMeasure`**: an isomorphism `Jac Ω → Jac Ω'` induced by a lattice-preserving
  matrix carries `jacMeasure Ω` to `jacMeasure Ω'` (uniqueness of Haar probability measures);
* **`eq_one_of_thetaNorm_eq_mul`**: hence if `‖θ‖_{Ω'}(Lz) = c ‖θ‖_Ω(z + s)` for all `z`, the
  constant is `c = 1` (both sides have `L²`-norm `2^{-g/2}`, `integral_thetaNormJac_sq`).
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set Matrix Filter

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The circle `t ↦ [t v]` in `Jac Ω` through a lattice vector `v`. -/
def circleToJac (Ω : Matrix ι ι ℂ) (v : ι → ℂ) (hv : v ∈ periodLattice Ω) :
    UnitAddCircle →+ Jac Ω :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ))
    ((Jac.mk Ω).comp (LinearMap.toSpanSingleton ℝ (ι → ℂ) v).toAddMonoidHom) (by
      intro x hx
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, zsmul_eq_mul, mul_one]
      rw [show ((n : ℝ)) • v = (n : ℤ) • v by rw [← Int.cast_smul_eq_zsmul ℝ]]
      rw [map_zsmul]
      rw [show Jac.mk Ω v = 0 from (QuotientAddGroup.eq_zero_iff v).2 hv, smul_zero])

theorem circleToJac_coe (Ω : Matrix ι ι ℂ) (v : ι → ℂ) (hv : v ∈ periodLattice Ω) (t : ℝ) :
    circleToJac Ω v hv (t : UnitAddCircle) = Jac.mk Ω (t • v) := rfl

theorem continuous_circleToJac (Ω : Matrix ι ι ℂ) (v : ι → ℂ) (hv : v ∈ periodLattice Ω) :
    Continuous (circleToJac Ω v hv) := by
  refine (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.2 ?_
  exact (Jac.continuous_mk Ω).comp (continuous_id.smul continuous_const)

theorem single_mem_periodLattice (Ω : Matrix ι ι ℂ) (i : ι) :
    (Pi.single i 1 : ι → ℂ) ∈ periodLattice Ω := by
  have h := intVec_mem_periodLattice Ω (Pi.single i 1)
  convert h using 1
  funext k
  simp [intVec, Pi.single_apply]

theorem col_mem_periodLattice (Ω : Matrix ι ι ℂ) (j : ι) :
    (fun k => Ω k j) ∈ periodLattice Ω := by
  have h := mulVec_intVec_mem_periodLattice Ω (Pi.single j 1)
  convert h using 1
  funext k
  simp [intVec, Pi.single_apply, mulVec, dotProduct]

/-- `[x, t] ↦ [x + Ωt]`, from the real torus onto the Jacobian. -/
def jacTorus (Ω : Matrix ι ι ℂ) : UnitAddTorus ι × UnitAddTorus ι →+ Jac Ω :=
  (∑ i, (circleToJac Ω (Pi.single i 1) (single_mem_periodLattice Ω i)).comp
    ((Pi.evalAddMonoidHom (fun _ : ι => UnitAddCircle) i).comp
      (AddMonoidHom.fst _ _))) +
  ∑ j, (circleToJac Ω (fun k => Ω k j) (col_mem_periodLattice Ω j)).comp
    ((Pi.evalAddMonoidHom (fun _ : ι => UnitAddCircle) j).comp (AddMonoidHom.snd _ _))

theorem continuous_jacTorus (Ω : Matrix ι ι ℂ) : Continuous (jacTorus Ω) := by
  have : ⇑(jacTorus Ω) = fun p => (∑ i, circleToJac Ω (Pi.single i 1)
      (single_mem_periodLattice Ω i) (p.1 i)) +
      ∑ j, circleToJac Ω (fun k => Ω k j) (col_mem_periodLattice Ω j) (p.2 j) := by
    funext p
    simp [jacTorus]
  rw [this]
  refine Continuous.add (continuous_finset_sum _ fun i _ => ?_)
    (continuous_finset_sum _ fun j _ => ?_)
  · exact (continuous_circleToJac _ _ _).comp ((continuous_apply i).comp continuous_fst)
  · exact (continuous_circleToJac _ _ _).comp ((continuous_apply j).comp continuous_snd)

theorem realVec_eq_sum (x : ι → ℝ) : realVec x = ∑ i, x i • (Pi.single i 1 : ι → ℂ) := by
  funext k
  simp [realVec, Finset.sum_apply, Pi.single_apply]

theorem mulVec_realVec_eq_sum (Ω : Matrix ι ι ℂ) (t : ι → ℝ) :
    Ω *ᵥ realVec t = ∑ j, t j • fun k => Ω k j := by
  funext k
  simp [realVec, Finset.sum_apply, mulVec, dotProduct, mul_comm]

theorem jacTorus_proj (Ω : Matrix ι ι ℂ) (x t : ι → ℝ) :
    jacTorus Ω (torusProj x, torusProj t) = Jac.mk Ω (realVec x + Ω *ᵥ realVec t) := by
  simp only [jacTorus, AddMonoidHom.add_apply, AddMonoidHom.finset_sum_apply,
    AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd,
    Pi.evalAddMonoidHom_apply, torusProj, circleToJac_coe]
  rw [realVec_eq_sum, mulVec_realVec_eq_sum, map_add, map_sum, map_sum]

theorem jacTorus_surjective {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) :
    Function.Surjective (jacTorus Ω) := by
  intro q
  obtain ⟨z, rfl⟩ := Jac.mk_surjective Ω q
  -- `z = x + Ωt` with `t = Y⁻¹ Im z`, `x = Re z - Re(Ω) t`
  set Y := imMat Ω
  set t : ι → ℝ := Y⁻¹ *ᵥ imVec z
  set x : ι → ℝ := fun i => (z i).re - ((Ω *ᵥ realVec t) i).re
  refine ⟨(torusProj x, torusProj t), ?_⟩
  rw [jacTorus_proj]
  congr 1
  funext i
  apply Complex.ext
  · simp [x, realVec]
  · have h1 : ((Ω *ᵥ realVec t) i).im = (Y *ᵥ t) i := by
      simp [Y, realVec, mulVec, dotProduct, Complex.im_sum]
    have h2 : Y *ᵥ t = imVec z := by
      simp only [t, mulVec_mulVec]
      rw [mul_nonsing_inv _ (isUnit_det_imMat hΩ.2), one_mulVec]
    simp only [Pi.add_apply, Complex.add_im, h1, h2]
    simp [x, realVec, imVec]

/-- The Haar probability measure of the torus `(ℝ/ℤ)^ι × (ℝ/ℤ)^ι`. -/
def torusMeasure2 (ι : Type*) [Fintype ι] : Measure (UnitAddTorus ι × UnitAddTorus ι) :=
  (Measure.pi fun _ : ι => AddCircle.haarAddCircle (T := 1)).prod
    (Measure.pi fun _ : ι => AddCircle.haarAddCircle (T := 1))

theorem measurable_torusProj : Measurable (torusProj (ι := ι)) :=
  measurable_pi_lambda _ fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)

theorem map_torusProj_prod :
    ((cubeMeasure ι).prod (cubeMeasure ι)).map (Prod.map torusProj torusProj) =
      torusMeasure2 ι := by
  haveI := isProbabilityMeasure_cubeMeasure (ι := ι)
  rw [← Measure.map_prod_map _ _ measurable_torusProj measurable_torusProj, map_torusProj_cube,
    torusMeasure2]

/-- **`jacMeasure Ω` is the image of the torus Haar measure.** -/
theorem jacMeasure_eq_map (Ω : Matrix ι ι ℂ) [Fact (IsSiegel Ω)] :
    jacMeasure Ω = (torusMeasure2 ι).map (jacTorus Ω) := by
  rw [← map_torusProj_prod, Measure.map_map (continuous_jacTorus Ω).measurable
    (measurable_torusProj.prodMap measurable_torusProj), jacMeasure]
  congr 1
  funext p
  exact (jacTorus_proj Ω p.1 p.2).symm

section Haar

variable (Ω : Matrix ι ι ℂ) [hΩ : Fact (IsSiegel Ω)]

instance isAddHaarMeasure_torusMeasure2 : (torusMeasure2 ι).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

instance isProbabilityMeasure_torusMeasure2 : IsProbabilityMeasure (torusMeasure2 ι) := by
  unfold torusMeasure2; infer_instance

instance isAddHaarMeasure_jacMeasure : (jacMeasure Ω).IsAddHaarMeasure := by
  rw [jacMeasure_eq_map]
  exact Measure.isAddHaarMeasure_map _ (jacTorus Ω) (continuous_jacTorus Ω)
    (jacTorus_surjective hΩ.out) (by rw [cocompact_eq_bot]; exact tendsto_bot)

instance isProbabilityMeasure_jacMeasure : IsProbabilityMeasure (jacMeasure Ω) := by
  rw [jacMeasure_eq_map]
  exact Measure.isProbabilityMeasure_map (continuous_jacTorus Ω).measurable.aemeasurable

end Haar

theorem continuous_jacMap (Ω Ω' L : Matrix ι ι ℂ)
    (hL : ∀ v ∈ periodLattice Ω, L *ᵥ v ∈ periodLattice Ω') : Continuous (jacMap Ω Ω' L hL) := by
  refine (Jac.isQuotientMap_mk Ω).continuous_iff.2 ?_
  have : (jacMap Ω Ω' L hL) ∘ (Jac.mk Ω) = (Jac.mk Ω') ∘ (L *ᵥ ·) := by
    funext z; exact jacMap_mk Ω Ω' L hL z
  rw [show (jacMap Ω Ω' L hL : Jac Ω → Jac Ω') ∘ (Jac.mk Ω : (ι → ℂ) → Jac Ω) =
    (Jac.mk Ω' : (ι → ℂ) → Jac Ω') ∘ (L *ᵥ ·) from this]
  exact (Jac.continuous_mk Ω').comp (continuous_const.matrix_mulVec continuous_id)

/-- **An isomorphism of Jacobians induced by a lattice-preserving matrix preserves
`jacMeasure`.** -/
theorem map_jacMap_jacMeasure {Ω Ω' L L' : Matrix ι ι ℂ} [Fact (IsSiegel Ω)]
    [Fact (IsSiegel Ω')] (hLL' : L * L' = 1)
    (hL : ∀ v ∈ periodLattice Ω, L *ᵥ v ∈ periodLattice Ω')
    (hL' : ∀ v ∈ periodLattice Ω', L' *ᵥ v ∈ periodLattice Ω) :
    (jacMeasure Ω).map (jacMap Ω Ω' L hL) = jacMeasure Ω' := by
  have hc := continuous_jacMap Ω Ω' L hL
  haveI : ((jacMeasure Ω).map (jacMap Ω Ω' L hL)).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map _ (jacMap Ω Ω' L hL) hc
      (fun y => ⟨jacMap Ω' Ω L' hL' y, jacMap_comp Ω' Ω L' L hL' hL hLL' y⟩)
      (by rw [cocompact_eq_bot]; exact tendsto_bot)
  haveI : IsProbabilityMeasure ((jacMeasure Ω).map (jacMap Ω Ω' L hL)) :=
    Measure.isProbabilityMeasure_map hc.aemeasurable
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- **The constant in the transformation law of `‖θ‖` is `1`** (`L²`-normalisation). -/
theorem eq_one_of_thetaNorm_eq_mul {Ω Ω' L L' : Matrix ι ι ℂ} (hΩ : IsSiegel Ω)
    (hΩ' : IsSiegel Ω') (hLL' : L * L' = 1)
    (hL : ∀ v ∈ periodLattice Ω, L *ᵥ v ∈ periodLattice Ω')
    (hL' : ∀ v ∈ periodLattice Ω', L' *ᵥ v ∈ periodLattice Ω) {c : ℝ} {s : ι → ℂ}
    (h : ∀ z, thetaNorm Ω' (L *ᵥ z) = c * thetaNorm Ω (z + s)) : c = 1 := by
  haveI : Fact (IsSiegel Ω) := ⟨hΩ⟩
  haveI : Fact (IsSiegel Ω') := ⟨hΩ'⟩
  -- `c ≥ 0`
  have hc0 : 0 ≤ c := by
    obtain ⟨e, he⟩ := thetaDivisor_compl_nonempty hΩ
    obtain ⟨w, rfl⟩ := Jac.mk_surjective Ω e
    have hpos : 0 < thetaNorm Ω w := by
      refine lt_of_le_of_ne (thetaNorm_nonneg Ω w) fun h0 => he ?_
      rw [← thetaNormJac_eq_zero_iff, thetaNormJac_mk, ← h0]
    have := h (w - s)
    rw [sub_add_cancel] at this
    have hnn := thetaNorm_nonneg Ω' (L *ᵥ (w - s))
    rw [this] at hnn
    exact (mul_nonneg_iff_of_pos_right hpos).1 hnn
  -- `c² = 1`
  have hcont := continuous_jacMap Ω Ω' L hL
  have hint := integral_thetaNormJac_sq Ω'
  rw [← map_jacMap_jacMeasure hLL' hL hL', integral_map hcont.aemeasurable
    ((continuous_thetaNormJac Ω').pow 2).aestronglyMeasurable] at hint
  have hfun : ∀ x, thetaNormJac Ω' (jacMap Ω Ω' L hL x) ^ 2 =
      c ^ 2 * thetaNormJac Ω (Jac.mk Ω s + x) ^ 2 := by
    intro x
    obtain ⟨z, rfl⟩ := Jac.mk_surjective Ω x
    rw [jacMap_mk, thetaNormJac_mk, h, ← map_add, thetaNormJac_mk, add_comm s z]
    ring
  simp_rw [hfun] at hint
  rw [integral_const_mul, integral_add_left_eq_self (μ := jacMeasure Ω)
    (fun x => thetaNormJac Ω x ^ 2), integral_thetaNormJac_sq] at hint
  have hK : (0 : ℝ) < (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
  have hc2 : c ^ 2 = 1 := by
    have := mul_right_cancel₀ hK.ne' (hint.trans (one_mul _).symm)
    exact this
  nlinarith [hc2, hc0]

end ArithCoh.Theta
