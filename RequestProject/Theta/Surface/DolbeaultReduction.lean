module

public import RequestProject.Theta.Surface.HodgeRank
public import RequestProject.Theta.Surface.ResearchProps

/-!
# MT5D: `card κ ≤ genus S` from the de Rham input D4 and the Hodge input D1–D3

* `reMulCLM a = (v ↦ Re (a v))`; `realPartForm f : RealForm S`, the real form `Re (f dz)` of a
  holomorphic form, with `realPartForm_isClosedForm` and
  `chainPeriod_realPartForm : chainPeriod C (Re f) = Re (∫_C f)`.
* `deRhamPeriodsExist_of_harmonicPeriodsExist`: D4's output `DeRhamPeriodsExist S m` is
  **necessary** for `HarmonicPeriodsExist S m` (equivalently for `card κ ≤ genus S`).
* `HodgeDecompositionExists S` (**D1–D3 output, a property of `S` alone**): every closed real form
  is `Re (f dz) + dφ` with `f` holomorphic and `φ : M → ℝ` differentiable in every chart. This is the
  Hodge theorem for `H¹_dR` of a compact Riemann surface.
* `segPeriod_sub_re_period`, `chainPeriod_sub_re_chainIntegral_eq_zero`: exact forms have zero
  periods on closed chart loops (fundamental theorem of calculus, telescoped along the chain).
* `hodgeRepresentativesExist_of_hodgeDecomposition`: hence every closed real form has the same loop
  periods as `Re f` for some holomorphic `f` (`HodgeRepresentativesExist S`).
* **D5** `harmonicPeriodsExist_of_deRhamPeriodsExist`, `card_le_genus_of_deRhamPeriodsExist`,
  `genusEqMarkingCard_of_deRhamPeriodsExist`, `riemannBilinear_of_deRhamPeriodsExist`, and the
  characterisation `card_le_genus_iff_deRhamPeriodsExist`: under the Hodge input,
  `card κ ≤ genus S ↔ DeRhamPeriodsExist S m`.
-/

@[expose] public noncomputable section

open Set Complex
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

namespace ArithCoh.Theta

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-! ### The real part of a holomorphic form -/

/-- `a ↦ (v ↦ Re (a v))`: the real covector of the complex number `a`. -/
def reMulCLM : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ reCLM).comp (ContinuousLinearMap.mul ℝ ℂ)

@[simp] theorem reMulCLM_apply (a v : ℂ) : reMulCLM a v = (a * v).re := rfl

/-- The real form `Re (f dz)` of a holomorphic form `f`. -/
def realPartForm (f : holForms S) : RealForm S where
  coeff i z := reMulCLM (f.1 i z)
  smooth i := reMulCLM.contDiff.comp_contDiffOn
    (((f.2.1 i).analyticOnNhd (S.chart i).open_target).restrictScalars (𝕜 := ℝ)).contDiffOn (S.chart i).open_target.uniqueDiffOn
  cocycle i j z hz := by
    have hf : f.1 i z = (canonicalCocycle S).coeff i j z * f.1 j (transition S.chart i j z) :=
      f.2.2.2 i j z hz
    rw [canonicalCocycle_coeff_of_mem S hz] at hf
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [reMulCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, smul_eq_mul, hf]
    ring_nf

theorem realPartForm_coeff (f : holForms S) (i : S.ι) (z : ℂ) :
    (realPartForm f).coeff i z = reMulCLM (f.1 i z) := rfl

/-- `d Re (f dz) = 0`: the derivative of `z ↦ (v ↦ Re (f z v))` is `w ↦ (v ↦ Re (f' z w v))`. -/
theorem realPartForm_isClosedForm (f : holForms S) : (realPartForm f).IsClosedForm := by
  intro i z hz v w
  have hd : DifferentiableAt ℂ (f.1 i) z :=
    (f.2.1 i).differentiableAt ((S.chart i).open_target.mem_nhds hz)
  set D := fderiv ℂ (f.1 i) z
  have hF : HasFDerivAt (fun z => reMulCLM (f.1 i z)) (reMulCLM.comp (D.restrictScalars ℝ)) z :=
    reMulCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)
  have hlin : ∀ v, D v = v * D 1 := fun v => by
    rw [← smul_eq_mul v (D 1), ← D.map_smul, smul_eq_mul, mul_one]
  change fderiv ℝ (fun z => reMulCLM (f.1 i z)) z v w = fderiv ℝ (fun z => reMulCLM (f.1 i z)) z w v
  rw [hF.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    reMulCLM_apply, hlin v, hlin w]
  ring_nf

theorem intervalIntegrable_period (f : holForms S) (i : S.ι) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) :
    IntervalIntegrable (fun t => deriv γ t • f.1 i (γ t)) MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  exact ((hγ.continuous_deriv le_rfl).continuousOn).smul
    ((f.2.1 i).continuousOn.comp hγ.continuous.continuousOn hmem)

theorem re_period (f : holForms S) (i : S.ι) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) :
    (period (holFormToDifferential S f) i γ).re =
      ∫ t in (0 : ℝ)..1, reMulCLM (f.1 i (γ t)) (deriv γ t) := by
  rw [period]
  simp only [coefficient_holFormToDifferential]
  rw [← reCLM_apply, ← reCLM.intervalIntegral_comp_comm (intervalIntegrable_period f i hγ hmem)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [reCLM_apply, reMulCLM_apply, smul_eq_mul, mul_comm]

theorem chainPeriod_realPartForm (f : holForms S) {n : ℕ} (C : ChartChain S n) :
    (realPartForm f).chainPeriod C = (chartChainIntegral S C f).re := by
  change _ = (C.integral (holFormToDifferential S f)).re
  rw [ChartChain.integral, Complex.re_sum, RealForm.chainPeriod]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [re_period f _ (C.smooth k) (C.mem k)]
  rfl

variable {κ : Type w} [Fintype κ]

/-- **D4's output is necessary**: holomorphic forms with prescribed real periods give closed real
forms (their real parts) with those periods. -/
theorem deRhamPeriodsExist_of_harmonicPeriodsExist [DecidableEq κ] {m : SymplecticMarking S κ}
    (h : HarmonicPeriodsExist S m) : DeRhamPeriodsExist S m := by
  intro u v
  obtain ⟨f, hf⟩ := h u v
  refine ⟨realPartForm f, realPartForm_isClosedForm f, fun i => ⟨?_, ?_⟩⟩
  · rw [chainPeriod_realPartForm]
    exact (hf i).1
  · rw [chainPeriod_realPartForm]
    exact (hf i).2

/-! ### Exact forms have zero loop periods -/

/-- One chart segment: the period of `α − Re (f dz) = dφ` is the difference of the endpoint
values of `φ`. -/
theorem segPeriod_sub_re_period (α : RealForm S) (f : holForms S) (φ : M → ℝ) (i : S.ι)
    (hφ : ∀ z ∈ (S.chart i).target,
      HasFDerivAt (φ ∘ (S.chart i).symm) (α.coeff i z - reMulCLM (f.1 i z)) z)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) :
    α.segPeriod i γ - (period (holFormToDifferential S f) i γ).re =
      φ ((S.chart i).symm (γ 1)) - φ ((S.chart i).symm (γ 0)) := by
  have hγ' : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hγc : ContinuousOn γ (uIcc (0 : ℝ) 1) := hγ.continuous.continuousOn
  have hαi : IntervalIntegrable (fun t => α.coeff i (γ t) (deriv γ t)) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable
      ((((α.smooth i).continuousOn).comp hγc hmem).clm_apply hγ'.continuousOn)
  have hfi : IntervalIntegrable (fun t => reMulCLM (f.1 i (γ t)) (deriv γ t))
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable
      ((reMulCLM.continuous.comp_continuousOn
        ((f.2.1 i).continuousOn.comp hγc hmem)).clm_apply hγ'.continuousOn)
  rw [re_period f i hγ hmem, RealForm.segPeriod, ← intervalIntegral.integral_sub hαi hfi]
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (φ ∘ (S.chart i).symm) (γ t))
      (α.coeff i (γ t) (deriv γ t) - reMulCLM (f.1 i (γ t)) (deriv γ t)) t := by
    intro t ht
    have := (hφ (γ t) (hmem ht)).comp_hasDerivAt t
      ((hγ.differentiable one_ne_zero t).hasDerivAt)
    simpa using this
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hαi.sub hfi)

/-- **Exact forms have zero periods on closed chart loops**: if `α − Re (f dz) = dφ` in every
chart, the loop periods of `α` are those of `Re f`. -/
theorem chainPeriod_sub_re_chainIntegral_eq_zero (α : RealForm S) (f : holForms S) (φ : M → ℝ)
    (hφ : ∀ i, ∀ z ∈ (S.chart i).target,
      HasFDerivAt (φ ∘ (S.chart i).symm) (α.coeff i z - reMulCLM (f.1 i z)) z)
    (γ : ChartLoop S) : α.chainPeriod γ.chain - (chainIntegral S γ f).re = 0 := by
  have hseg : ∀ k, α.segPeriod (γ.chain.index k) (γ.chain.curve k) -
      (period (holFormToDifferential S f) (γ.chain.index k) (γ.chain.curve k)).re =
      φ ((S.chart (γ.chain.index k)).symm (γ.chain.curve k 1)) -
        φ ((S.chart (γ.chain.index k)).symm (γ.chain.curve k 0)) := fun k =>
    segPeriod_sub_re_period α f φ _ (hφ _) (γ.chain.smooth k) (γ.chain.mem k)
  rw [chainIntegral_apply, ChartChain.integral, Complex.re_sum, RealForm.chainPeriod,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => hseg k, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hjoin : ∀ k : Fin γ.len,
      φ ((S.chart (γ.chain.index k.castSucc)).symm (γ.chain.curve k.castSucc 1)) =
      φ ((S.chart (γ.chain.index k.succ)).symm (γ.chain.curve k.succ 0)) := fun k => by
    rw [γ.chain.join k]
  have hclosed :
      φ ((S.chart (γ.chain.index (Fin.last γ.len))).symm (γ.chain.curve (Fin.last γ.len) 1)) =
      φ ((S.chart (γ.chain.index 0)).symm (γ.chain.curve 0 0)) := by
    have := γ.closed
    unfold ChartChain.finish ChartChain.start at this
    rw [this]
  simp only [hjoin, hclosed]
  ring

/-! ### The Hodge input (D1–D3) and the assembly (D5) -/

variable (S) in
/-- **D1–D3 output (Hodge theorem for `H¹_dR`, a property of the surface only)**: every closed
real form is `Re (f dz) + dφ` with `f` holomorphic and `φ : M → ℝ` differentiable in every chart.
Classical for compact Riemann surfaces: `α − dφ` is the harmonic representative, and a real
harmonic 1-form is `Re (f dz)` with `f dz = 2 ∂`-part holomorphic. -/
def HodgeDecompositionExists : Prop :=
  ∀ α : RealForm S, α.IsClosedForm → ∃ (f : holForms S) (φ : M → ℝ), ∀ i, ∀ z ∈ (S.chart i).target,
    HasFDerivAt (φ ∘ (S.chart i).symm) (α.coeff i z - reMulCLM (f.1 i z)) z

variable (S) in
/-- Period form of the Hodge input: every closed real form has the loop periods of the real part of
a holomorphic form. -/
def HodgeRepresentativesExist : Prop :=
  ∀ α : RealForm S, α.IsClosedForm → ∃ f : holForms S, ∀ γ : ChartLoop S,
    α.chainPeriod γ.chain = (chainIntegral S γ f).re

theorem hodgeRepresentativesExist_of_hodgeDecomposition (h : HodgeDecompositionExists S) :
    HodgeRepresentativesExist S := by
  intro α hα
  obtain ⟨f, φ, hφ⟩ := h α hα
  exact ⟨f, fun γ => sub_eq_zero.1 (chainPeriod_sub_re_chainIntegral_eq_zero α f φ hφ γ)⟩

/-- **D5**: the Hodge input turns closed real forms with prescribed periods into holomorphic ones. -/
theorem harmonicPeriodsExist_of_deRhamPeriodsExist [DecidableEq κ] (hH : HodgeRepresentativesExist S)
    {m : SymplecticMarking S κ} (hD : DeRhamPeriodsExist S m) : HarmonicPeriodsExist S m := by
  intro u v
  obtain ⟨α, hα, hper⟩ := hD u v
  obtain ⟨f, hf⟩ := hH α hα
  refine ⟨f, fun i => ⟨?_, ?_⟩⟩
  · rw [SymplecticMarking.A_apply, ← hf]
    exact (hper i).1
  · rw [SymplecticMarking.B_apply, ← hf]
    exact (hper i).2

theorem card_le_genus_of_deRhamPeriodsExist [DecidableEq κ] [CompactSpace M] [T2Space M]
    (hH : HodgeRepresentativesExist S) {m : SymplecticMarking S κ} (hD : DeRhamPeriodsExist S m) :
    Fintype.card κ ≤ genus S :=
  card_le_genus_of_harmonicPeriodsExist (harmonicPeriodsExist_of_deRhamPeriodsExist hH hD)

theorem genusEqMarkingCard_of_deRhamPeriodsExist [DecidableEq κ] [CompactSpace M] [T2Space M]
    (hH : HodgeRepresentativesExist S) {m : SymplecticMarking S κ} (hD : DeRhamPeriodsExist S m) :
    GenusEqMarkingCard S m :=
  genusEqMarkingCard_of_harmonicPeriodsExist (harmonicPeriodsExist_of_deRhamPeriodsExist hH hD)

theorem riemannBilinear_of_deRhamPeriodsExist [DecidableEq κ] [CompactSpace M] [T2Space M]
    (hH : HodgeRepresentativesExist S) {m : SymplecticMarking S κ} (hD : DeRhamPeriodsExist S m) :
    RiemannBilinear S m :=
  riemannBilinear_of_harmonicPeriodsExist (harmonicPeriodsExist_of_deRhamPeriodsExist hH hD)

/-- **MT5D, characterisation**: under the Hodge input, `card κ ≤ genus S` holds exactly for the
markings satisfying D4's output `DeRhamPeriodsExist`. (By `PoincareDualObstruction.lean`, some
markings do not.) -/
theorem card_le_genus_iff_deRhamPeriodsExist [DecidableEq κ] [CompactSpace M] [T2Space M]
    (hH : HodgeRepresentativesExist S) (m : SymplecticMarking S κ) :
    Fintype.card κ ≤ genus S ↔ DeRhamPeriodsExist S m :=
  ⟨fun h => deRhamPeriodsExist_of_harmonicPeriodsExist
      ((harmonicPeriodsExist_iff_card_le_genus m).2 h),
    card_le_genus_of_deRhamPeriodsExist hH⟩

/-- The same with the Hodge input in decomposition form. -/
theorem card_le_genus_of_hodgeDecomposition [DecidableEq κ] [CompactSpace M] [T2Space M]
    (hH : HodgeDecompositionExists S) {m : SymplecticMarking S κ} (hD : DeRhamPeriodsExist S m) :
    Fintype.card κ ≤ genus S :=
  card_le_genus_of_deRhamPeriodsExist (hodgeRepresentativesExist_of_hodgeDecomposition hH) hD

end ArithCoh.Theta
