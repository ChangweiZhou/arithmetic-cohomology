module

public import RequestProject.Theta.Surface.DolbeaultXSigmaForm
public import RequestProject.Archimedean.ComplexFibreScalarExteriorLaplacianIntegral
public import RequestProject.Archimedean.ComplexFibreScalarRealMeanZeroCorrection
public import RequestProject.Archimedean.ComplexFibreCompact
public import RequestProject.Archimedean.ComplexFibreHausdorff

/-!
# D1–D3 on `X_σ`: `HodgeDecompositionExistsSmooth` for the partition atlas

For a closed `C^∞` real form `α` on the partition atlas `S` of `X_σ` (connected):

1. `ω := coherentOfReal α` is its `(0,1)`-part; `g := ∂̄* ω` is a global smooth scalar
   (the built formal adjoint). In a partition chart `g = −A⁻¹ ∂(antiCoef ∘ α)`, which is real
   because `α` is closed (`formalAdjoint_coherentOfReal_im`), and `∫ g = ⟨∂̄* ω, 1⟩ = ⟨ω, ∂̄ 1⟩ = 0`
   (`formalAdjoint_integral_zero`, from the built adjoint graph).
2. The built real mean-zero solver gives a real smooth `v` with `Δ v = ∂̄* ∂̄ v = g`.
3. `β := α − dφ` with `φ = Re v` satisfies `∂ (conj F) = 0` for `F = holoCoef ∘ β`, so `F` is
   holomorphic in every partition chart (Cauchy–Riemann), and the `F`'s glue to a junk-free
   holomorphic form `f ∈ holForms S`, with `α − Re (f dz) = dφ`.

Main result: `hodgeDecompositionExistsSmooth_xSigma`; then
`card_le_genus_xSigma_of_deRhamPeriodsExistSmooth` (MT5D on `X_σ`, given D4).
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

namespace ArithCoh.Theta

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "ψ" => complexFibreGlobalChartAt C σ hSmooth
local notation "Φ" => complexFibreLineFrameChart C σ hSmooth O

local instance dolbeaultXSigmaTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance dolbeaultXSigmaMeasurableSpace : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance dolbeaultXSigmaBorelSpace : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable {P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)}
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "SX" => complexFibrePartitionHolAtlas C σ hSmooth P
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A

/-! ### Step 1: the forcing `∂̄* α^{0,1}` is real with mean zero -/

variable (P) in
/-- `∫ ∂̄* ω = 0` for every coherent smooth `(0,1)`-form (test the adjoint graph against `1`). -/
theorem formalAdjoint_integral_zero (η : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    (∫ p, (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A η).val p ∂μ) = 0 := by
  set f := complexFibreSmoothScalarConstant C σ hSmooth 1
  have hg := complexFibreScalarDbarAdjoint_graph_ofSmooth C σ hSmooth P A η
  change (complexFibreSmoothScalarFormToL2 C σ hSmooth P η,
    complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
      (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A η)) ∈
      (complexFibreScalarClosedDbar C σ hSmooth P A).adjoint.graph at hg
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint
      (complexFibreScalarClosedDbar_denseDomain C σ hSmooth P A),
    Submodule.mem_adjoint_iff] at hg
  have hf : (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f,
      complexFibreSmoothScalarFormToL2 C σ hSmooth P (complexFibreGlobalScalarDbar C σ hSmooth f)) ∈
      (complexFibreScalarClosedDbar C σ hSmooth P A).graph := by
    rw [complexFibreScalarClosedDbar_graph]
    exact complexFibreScalarDbarProductGraph_smooth C σ hSmooth P A f
  have h := (sub_eq_zero.mp (hg _ _ hf)).symm
  rw [complexFibreSmoothScalarFormToL2_inner, complexFibreSmoothScalarConstant_dbar,
    complexFibreIntegratedScalarFormPairing_eq_unitInner, map_zero, inner_zero_left,
    complexFibreSmoothScalarToAreaL2_inner, complexFibreIntegratedLinePairing_global_scalar] at h
  change (∫ p, star (1 : ℂ) * (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A η).val p ∂μ)
    = 0 at h
  simpa only [star_one, one_mul] using h

/-- A point read in a partition frame chart. -/
theorem scalar_eq_inChart (g : complexFibreSmoothScalarSubmodule C σ hSmooth) (i : P.frames)
    {p : ComplexRationalPoint C σ} (hp : p ∈ (Φ i.val).source) :
    g.val p = complexFibreScalarInChart C σ hSmooth g.val i.val.center ((Φ i.val) p) := by
  change g.val p = g.val ((Φ i.val).symm ((Φ i.val) p))
  rw [(Φ i.val).left_inv hp]

/-- The coefficient of `α^{0,1}` near a point of a partition chart is `antiCoef ∘ α`, so
`∂` of it is computed from `α`. -/
theorem localDpartial_coherentOfReal (α : SmoothRealForm SX) (i : P.frames) {w : ℂ}
    (hw : w ∈ (Φ i.val).target) :
    localDpartial (complexFibreOriginalScalarFormCoefficient C σ hSmooth (coherentOfReal α) i.val)
      w = localDpartial (fun u => antiCoef (α.coeff i u)) w := by
  have heq : complexFibreOriginalScalarFormCoefficient C σ hSmooth (coherentOfReal α) i.val =ᶠ[𝓝 w]
      fun u => antiCoef (α.coeff i u) := by
    filter_upwards [(Φ i.val).open_target.mem_nhds hw] with u hu
    exact coherentOfReal_coefficient α i hu
  unfold localDpartial
  rw [heq.fderiv_eq]

theorem realForm_differentiableAt (α : SmoothRealForm SX) (i : P.frames) {w : ℂ}
    (hw : w ∈ (Φ i.val).target) : DifferentiableAt ℝ (α.coeff i) w :=
  ((α.smooth i).contDiffAt ((Φ i.val).open_target.mem_nhds hw)).differentiableAt (by simp)

/-- **The forcing is real** for a closed `α`. -/
theorem formalAdjoint_coherentOfReal_im (α : SmoothRealForm SX) (hα : α.IsClosedForm)
    (p : ComplexRationalPoint C σ) :
    ((complexFibreSmoothScalarFormalAdjoint C σ hSmooth A (coherentOfReal α)).val p).im = 0 := by
  set i := frameAt C σ hSmooth P p
  have hp : p ∈ (Φ i.val).source := mem_complexFibrePartitionFrameAt C σ hSmooth P p
  have hw : (Φ i.val) p ∈ (Φ i.val).target := (Φ i.val).map_source hp
  rw [scalar_eq_inChart _ i hp, complexFibreSmoothScalarFormalAdjoint_in_chart C σ hSmooth A _ _ _ hw,
    complexFibreScalarFormalAdjointCoefficient, localDpartial_coherentOfReal α i hw]
  have him := localDpartial_antiCoef_im (realForm_differentiableAt α i hw) (hα i _ hw)
  rw [← ofReal_inv, ← ofReal_neg, mul_comm, im_mul_ofReal, him, zero_mul]

/-! ### Steps 2–3: solve, and read off the holomorphic form -/

/-- The chart function of the real part of a smooth scalar is `C^∞` on partition targets. -/
theorem re_inChart_contDiffAt (v : complexFibreSmoothScalarSubmodule C σ hSmooth) (i : P.frames)
    {w : ℂ} (hw : w ∈ (Φ i.val).target) :
    ContDiffAt ℝ ∞ ((fun x => (v.val x).re) ∘ (Φ i.val).symm) w :=
  reCLM.contDiff.contDiffAt.comp w
    (complexFibreScalarInChart_contDiffAt C σ hSmooth v.val i.val.center w v.property hw.1)

/-- The `(1,0)`-coefficient of `α − dφ` in the chart `i`. -/
def hodgeCoef (α : SmoothRealForm SX) (φ : ComplexRationalPoint C σ → ℝ) (i : P.frames)
    (w : ℂ) : ℂ :=
  holoCoef (α.coeff i w - fderiv ℝ (φ ∘ (Φ i.val).symm) w)

open scoped Classical in
/-- The junk-free family of `hodgeCoef`s. -/
def hodgeFamily (α : SmoothRealForm SX) (φ : ComplexRationalPoint C σ → ℝ) :
    (SX).ι → ℂ → ℂ :=
  fun i w => if w ∈ (Φ i.val).target then hodgeCoef α φ i w else 0

theorem localDpartial_two_mul_sub {a b : ℂ → ℂ} {w : ℂ} (ha : DifferentiableAt ℝ a w)
    (hb : DifferentiableAt ℝ b w) :
    localDpartial (fun u => 2 * (a u - b u)) w = 2 * (localDpartial a w - localDpartial b w) := by
  have h : HasFDerivAt (fun u => 2 * (a u - b u)) ((2 : ℂ) • (fderiv ℝ a w - fderiv ℝ b w)) w :=
    (ha.hasFDerivAt.sub hb.hasFDerivAt).const_mul (2 : ℂ)
  unfold localDpartial
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
  ring

/-- A real smooth scalar equals the complexification of its real part, read in a chart. -/
theorem inChart_eq_ofReal (v : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hvr : ∀ p, (v.val p).im = 0) (i : P.frames) :
    complexFibreScalarInChart C σ hSmooth v.val i.val.center =
      fun u => ((((fun x => (v.val x).re) ∘ (Φ i.val).symm) u : ℝ) : ℂ) := by
  funext u
  change v.val ((Φ i.val).symm u) = (((v.val ((Φ i.val).symm u)).re : ℝ) : ℂ)
  exact Complex.ext rfl (by simp [hvr])

/-- **Step 3 (Cauchy–Riemann)**: if `Δ v = ∂̄* α^{0,1}` with `v` real, the `(1,0)`-coefficient
of `α − d(Re v)` is holomorphic in every partition chart. -/
theorem hodgeCoef_differentiableAt (α : SmoothRealForm SX)
    (v : complexFibreSmoothScalarSubmodule C σ hSmooth) (hvr : ∀ p, (v.val p).im = 0)
    (hvL : complexFibreSmoothScalarLaplacian C σ hSmooth A v =
      complexFibreSmoothScalarFormalAdjoint C σ hSmooth A (coherentOfReal α))
    (i : P.frames) {w : ℂ} (hw : w ∈ (Φ i.val).target) :
    DifferentiableAt ℂ (hodgeCoef α (fun x => (v.val x).re) i) w := by
  set φ : ComplexRationalPoint C σ → ℝ := fun x => (v.val x).re
  have hc : ∀ u ∈ (Φ i.val).target, ContDiffAt ℝ ∞ (φ ∘ (Φ i.val).symm) u :=
    fun u hu => re_inChart_contDiffAt v i hu
  set a := complexFibreOriginalScalarFormCoefficient C σ hSmooth (coherentOfReal α) i.val
  set b := complexFibreOriginalScalarFormCoefficient C σ hSmooth
    (complexFibreGlobalScalarDbar C σ hSmooth v) i.val
  have ha : DifferentiableAt ℝ a w :=
    ((complexFibreOriginalScalarFormCoefficient_smooth C σ hSmooth _ i.val).contDiffAt
      ((Φ i.val).open_target.mem_nhds hw)).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b w :=
    ((complexFibreOriginalScalarFormCoefficient_smooth C σ hSmooth _ i.val).contDiffAt
      ((Φ i.val).open_target.mem_nhds hw)).differentiableAt (by simp)
  have heq : (fun u => (starRingEnd ℂ) (hodgeCoef α φ i u)) =ᶠ[𝓝 w] fun u => 2 * (a u - b u) := by
    filter_upwards [(Φ i.val).open_target.mem_nhds hw] with u hu
    have h2 : (starRingEnd ℂ) (hodgeCoef α φ i u) =
        2 * antiCoef (α.coeff i u - fderiv ℝ (φ ∘ (Φ i.val).symm) u) := by
      rw [antiCoef_eq, hodgeCoef]
      ring
    rw [h2, show antiCoef (α.coeff i u - fderiv ℝ (φ ∘ (Φ i.val).symm) u) =
        antiCoef (α.coeff i u) - antiCoef (fderiv ℝ (φ ∘ (Φ i.val).symm) u) from
      map_sub antiCoefCLM _ _]
    have hau : a u = antiCoef (α.coeff i u) := coherentOfReal_coefficient α i hu
    have hbu : b u = antiCoef (fderiv ℝ (φ ∘ (Φ i.val).symm) u) := by
      change complexFibreOriginalScalarFormCoefficient C σ hSmooth
        (complexFibreGlobalScalarDbar C σ hSmooth v) i.val u = _
      rw [complexFibreOriginalScalarFormCoefficient_dbar C σ hSmooth v i.val u hu,
        inChart_eq_ofReal v hvr i, localDbar_ofReal ((hc u hu).differentiableAt (by simp))]
    rw [hau, hbu]
  have hab : localDpartial a w = localDpartial b w := by
    have h1 := complexFibreSmoothScalarFormalAdjoint_in_chart C σ hSmooth A (coherentOfReal α)
      i.val w hw
    have h2 := complexFibreSmoothScalarFormalAdjoint_in_chart C σ hSmooth A
      (complexFibreGlobalScalarDbar C σ hSmooth v) i.val w hw
    unfold complexFibreSmoothScalarLaplacian at hvL
    rw [hvL, h1] at h2
    unfold complexFibreScalarFormalAdjointCoefficient at h2
    have hA : -((A.weight i.val w : ℂ)⁻¹) ≠ 0 :=
      neg_ne_zero.2 (inv_ne_zero (ofReal_ne_zero.2 (A.positive i.val w hw).ne'))
    exact mul_left_cancel₀ hA h2
  have hzero : localDpartial (fun u => (starRingEnd ℂ) (hodgeCoef α φ i u)) w = 0 := by
    have : localDpartial (fun u => (starRingEnd ℂ) (hodgeCoef α φ i u)) w =
        localDpartial (fun u => 2 * (a u - b u)) w := by
      unfold localDpartial
      rw [heq.fderiv_eq]
    rw [this, localDpartial_two_mul_sub ha hb, hab, sub_self, mul_zero]
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (φ ∘ (Φ i.val).symm)) w :=
    ((hc w hw).fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (hodgeCoef α φ i) w :=
    holoCoefCLM.differentiableAt.comp w ((realForm_differentiableAt α i hw).sub hd2)
  exact differentiableAt_of_localDpartial_conj hG hzero

/-- The `(1,0)`-coefficients transform like those of `dz`. -/
theorem hodgeCoef_transition (α : SmoothRealForm SX)
    (v : complexFibreSmoothScalarSubmodule C σ hSmooth) (i j : P.frames) {w : ℂ}
    (hw : w ∈ (transition (SX).chart i j).source) :
    hodgeCoef α (fun x => (v.val x).re) i w =
      deriv (transition (SX).chart i j) w *
        hodgeCoef α (fun x => (v.val x).re) j (transition (SX).chart i j w) := by
  set φ : ComplexRationalPoint C σ → ℝ := fun x => (v.val x).re
  change w ∈ ((Φ i.val).symm.trans (Φ j.val)).source at hw
  set τ := (Φ i.val).symm.trans (Φ j.val)
  change hodgeCoef α φ i w = deriv τ w * hodgeCoef α φ j (τ w)
  have hco := α.cocycle i j w hw
  change α.coeff i w = (α.coeff j (τ w)).comp (deriv τ w • (1 : ℂ →L[ℝ] ℂ)) at hco
  have hτ := (frameFrame_transition_analyticAt C σ hSmooth i.val j.val hw).differentiableAt
  have hτw : τ w ∈ (Φ j.val).target := (Φ j.val).map_source hw.2
  have hev : (φ ∘ (Φ i.val).symm) =ᶠ[𝓝 w] (φ ∘ (Φ j.val).symm) ∘ τ := by
    filter_upwards [τ.open_source.mem_nhds hw] with u hu
    have h2 : (Φ i.val).symm u ∈ (Φ j.val).source := hu.2
    change φ ((Φ i.val).symm u) = φ ((Φ j.val).symm ((Φ j.val) ((Φ i.val).symm u)))
    rw [(Φ j.val).left_inv h2]
  have hdφ : fderiv ℝ (φ ∘ (Φ i.val).symm) w =
      (fderiv ℝ (φ ∘ (Φ j.val).symm) (τ w)).comp (deriv τ w • (1 : ℂ →L[ℝ] ℂ)) := by
    rw [hev.fderiv_eq, ← fderiv_eq_deriv_smul_one hτ]
    exact fderiv_comp w ((re_inChart_contDiffAt v j hτw).differentiableAt (by simp))
      (hτ.restrictScalars ℝ)
  unfold hodgeCoef
  rw [hco, hdφ, ← ContinuousLinearMap.sub_comp, holoCoef_comp_smul]

/-- The glued holomorphic form. -/
def hodgeForm (α : SmoothRealForm SX) (v : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hhol : ∀ i : P.frames, ∀ w ∈ (Φ i.val).target,
      DifferentiableAt ℂ (hodgeCoef α (fun x => (v.val x).re) i) w) : holForms SX :=
  ⟨hodgeFamily α (fun x => (v.val x).re), by
    classical
    refine ⟨fun i w hw => ?_, fun i w hw => if_neg hw, fun i j w hw => ?_⟩
    · refine ((hhol i w hw).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [(Φ i.val).open_target.mem_nhds hw] with u hu
      exact if_pos hu
    · have hwi : w ∈ (Φ i.val).target := hw.1
      have hwj : transition (SX).chart i j w ∈ (Φ j.val).target := (Φ j.val).map_source hw.2
      rw [canonicalCocycle_coeff_of_mem _ hw]
      simp only [hodgeFamily, if_pos hwi, if_pos hwj]
      exact hodgeCoef_transition α v i j hw⟩

/-! ### The theorem -/

/-- **D1–D3 on `X_σ`: every closed `C^∞` real form on the partition atlas is
`Re (f dz) + dφ`.** -/
theorem hodgeDecompositionExistsSmooth_xSigma
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) :
    HodgeDecompositionExistsSmooth SX := by
  intro α hα
  let A₀ := complexFibreSmoothAreaDensityOfPartition C σ hSmooth O P
  obtain ⟨v, hvr, hvL, -, -⟩ := complexFibreScalar_exists_real_smooth_meanZero_solution C σ
    hSmooth P A₀ hConnected _ (formalAdjoint_coherentOfReal_im A₀ α hα)
    (formalAdjoint_integral_zero P A₀ (coherentOfReal α))
  have hhol := fun (i : P.frames) w (hw : w ∈ (Φ i.val).target) =>
    hodgeCoef_differentiableAt A₀ α v hvr hvL i hw
  refine ⟨hodgeForm α v hhol, fun x => (v.val x).re, fun i w hw => ?_⟩
  have hf : (hodgeForm α v hhol).1 i w = hodgeCoef α (fun x => (v.val x).re) i w := by
    change hodgeFamily α _ i w = _
    simp only [hodgeFamily, if_pos (show w ∈ (Φ i.val).target from hw)]
  rw [hf, hodgeCoef, reMulCLM_holoCoef, sub_sub_cancel]
  exact ((re_inChart_contDiffAt v i hw).differentiableAt (by simp)).hasFDerivAt

/-- **MT5D on `X_σ` (given D4)**: a marking of the partition atlas with `C^∞` closed forms of
prescribed periods has `card κ ≤ genus`. -/
theorem card_le_genus_xSigma_of_deRhamPeriodsExistSmooth
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    {κ : Type*} [Fintype κ] [DecidableEq κ] {m : SymplecticMarking SX κ}
    (hD : DeRhamPeriodsExistSmooth SX m) : Fintype.card κ ≤ genus SX := by
  haveI := complexRationalPoint_compactSpace C σ
  haveI := complexRationalPoint_t2Space C σ
  exact card_le_genus_of_deRhamPeriodsExistSmooth (hodgeDecompositionExistsSmooth_xSigma hConnected) hD

theorem genusEqMarkingCard_xSigma_of_deRhamPeriodsExistSmooth
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    {κ : Type*} [Fintype κ] [DecidableEq κ] {m : SymplecticMarking SX κ}
    (hD : DeRhamPeriodsExistSmooth SX m) : GenusEqMarkingCard SX m := by
  haveI := complexRationalPoint_compactSpace C σ
  haveI := complexRationalPoint_t2Space C σ
  exact genusEqMarkingCard_of_deRhamPeriodsExistSmooth
    (hodgeDecompositionExistsSmooth_xSigma hConnected) hD

theorem riemannBilinear_xSigma_of_deRhamPeriodsExistSmooth
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    {κ : Type*} [Fintype κ] [DecidableEq κ] {m : SymplecticMarking SX κ}
    (hD : DeRhamPeriodsExistSmooth SX m) : RiemannBilinear SX m := by
  haveI := complexRationalPoint_compactSpace C σ
  haveI := complexRationalPoint_t2Space C σ
  exact riemannBilinear_of_deRhamPeriodsExistSmooth
    (hodgeDecompositionExistsSmooth_xSigma hConnected) hD

/-- On `X_σ`: `card κ ≤ genus` iff the marking satisfies D4's output. -/
theorem card_le_genus_xSigma_iff_deRhamPeriodsExistSmooth
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    {κ : Type*} [Fintype κ] [DecidableEq κ] (m : SymplecticMarking SX κ) :
    Fintype.card κ ≤ genus SX ↔ DeRhamPeriodsExistSmooth SX m := by
  haveI := complexRationalPoint_compactSpace C σ
  haveI := complexRationalPoint_t2Space C σ
  exact card_le_genus_iff_deRhamPeriodsExistSmooth
    (hodgeDecompositionExistsSmooth_xSigma hConnected) m

end ArithCoh.Theta
