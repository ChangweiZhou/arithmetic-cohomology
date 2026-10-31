import FaltingsArakelovAlgebraicMeromorphicLocalFormPoints
import FaltingsArakelovAdmissibleOmegaFrameChart

/-! # M5ce-close, Green dictionary, step 2 (analytic toolkit): chart-holomorphic point functions

`Φ_y = arakelovGreenPoleChart y`.

* `M5ceChartAnalyticAt y F`: `F = g ∘ Φ_y` near `y` with `g` holomorphic at `Φ_y(y)`; closed
  under constants, products, inverses and quotients by functions not vanishing at `y`.
* `m5ce_chartAnalyticAt_pointEval`: `q ↦` the point evaluation (`actualPointEvaluation`) of a
  regular function on an open `V ∋ y` of `X_σ`.
* `m5ce_chartAnalyticAt_value`: `q ↦` the value at `q` of a regular function on an open of `X`
  containing the centre of `y`.
* `m5ce_logNorm_harmonic_of_chartAnalyticAt`: if `F(y) ≠ 0`, then near `y` (inside any open
  `S ∋ y`) `log ‖F‖` is the real part of a real smooth `Δ_F`-harmonic scalar.
* `m5ce_coord_ratio`: two coordinates of a line differ by a ratio: `e x = e t · (a x / a t)`.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.RootCoordinateRefinement
open scoped Topology Classical

namespace ArithCoh.Faltings.RR

/-- **Two coordinates of a line differ by a ratio.** -/
theorem m5ce_coord_ratio {V : Type*} [AddCommGroup V] [Module ℂ V] (e a : V ≃ₗ[ℂ] ℂ) (x t : V)
    (ht : a t ≠ 0) : e x = e t * (a x / a t) := by
  have hx : x = a x • a.symm 1 := by
    apply a.injective; rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hT : t = a t • a.symm 1 := by
    apply a.injective; rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [hx]
  conv_rhs => rw [hT]
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_smul, LinearEquiv.apply_symm_apply,
    smul_eq_mul, mul_one]
  field_simp

section ChartAnalytic
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance m5ceCATopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- `F` is, near `y`, a holomorphic function of the canonical chart coordinate at `y`. -/
def M5ceChartAnalyticAt (y : ComplexRationalPoint C σ) (F : ComplexRationalPoint C σ → ℂ) :
    Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g (arakelovGreenPoleChart C σ hSmooth y y) ∧
    ∀ᶠ q in 𝓝 y, F q = g (arakelovGreenPoleChart C σ hSmooth y q)

variable {C σ hSmooth}

theorem M5ceChartAnalyticAt.apply_self {y : ComplexRationalPoint C σ}
    {F : ComplexRationalPoint C σ → ℂ} {g : ℂ → ℂ}
    (h : ∀ᶠ q in 𝓝 y, F q = g (arakelovGreenPoleChart C σ hSmooth y q)) :
    F y = g (arakelovGreenPoleChart C σ hSmooth y y) := h.self_of_nhds

theorem M5ceChartAnalyticAt.congr {y : ComplexRationalPoint C σ}
    {F G : ComplexRationalPoint C σ → ℂ} (hF : M5ceChartAnalyticAt C σ hSmooth y F)
    (h : ∀ᶠ q in 𝓝 y, F q = G q) : M5ceChartAnalyticAt C σ hSmooth y G := by
  obtain ⟨g, hg, hFg⟩ := hF
  exact ⟨g, hg, (hFg.and h).mono fun q hq => hq.2.symm.trans hq.1⟩

theorem m5ce_chartAnalyticAt_const (y : ComplexRationalPoint C σ) (c : ℂ) :
    M5ceChartAnalyticAt C σ hSmooth y (fun _ => c) :=
  ⟨fun _ => c, analyticAt_const, Eventually.of_forall fun _ => rfl⟩

theorem M5ceChartAnalyticAt.mul {y : ComplexRationalPoint C σ}
    {F G : ComplexRationalPoint C σ → ℂ} (hF : M5ceChartAnalyticAt C σ hSmooth y F)
    (hG : M5ceChartAnalyticAt C σ hSmooth y G) :
    M5ceChartAnalyticAt C σ hSmooth y (fun q => F q * G q) := by
  obtain ⟨f, hf, hFf⟩ := hF
  obtain ⟨g, hg, hGg⟩ := hG
  exact ⟨fun z => f z * g z, hf.mul hg, (hFf.and hGg).mono fun q hq => by simp only [hq.1, hq.2]⟩

theorem M5ceChartAnalyticAt.inv {y : ComplexRationalPoint C σ}
    {F : ComplexRationalPoint C σ → ℂ} (hF : M5ceChartAnalyticAt C σ hSmooth y F)
    (hy : F y ≠ 0) : M5ceChartAnalyticAt C σ hSmooth y (fun q => (F q)⁻¹) := by
  obtain ⟨f, hf, hFf⟩ := hF
  have hf0 : f (arakelovGreenPoleChart C σ hSmooth y y) ≠ 0 := by
    rwa [← M5ceChartAnalyticAt.apply_self hFf]
  exact ⟨fun z => (f z)⁻¹, hf.inv hf0, hFf.mono fun q hq => by simp only [hq]⟩

theorem M5ceChartAnalyticAt.div {y : ComplexRationalPoint C σ}
    {F G : ComplexRationalPoint C σ → ℂ} (hF : M5ceChartAnalyticAt C σ hSmooth y F)
    (hG : M5ceChartAnalyticAt C σ hSmooth y G) (hy : G y ≠ 0) :
    M5ceChartAnalyticAt C σ hSmooth y (fun q => F q / G q) := by
  simpa only [div_eq_mul_inv] using hF.mul (hG.inv hy)

theorem m5ce_chartAnalyticAt_prod {ι : Type*} (s : Finset ι) (y : ComplexRationalPoint C σ)
    (F : ι → ComplexRationalPoint C σ → ℂ)
    (hF : ∀ i ∈ s, M5ceChartAnalyticAt C σ hSmooth y (F i)) :
    M5ceChartAnalyticAt C σ hSmooth y (fun q => ∏ i ∈ s, F i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m5ce_chartAnalyticAt_const (hSmooth := hSmooth) y 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- A chart-holomorphic function not vanishing at `y` does not vanish near `y`. -/
theorem M5ceChartAnalyticAt.eventually_ne {y : ComplexRationalPoint C σ}
    {F : ComplexRationalPoint C σ → ℂ} (hF : M5ceChartAnalyticAt C σ hSmooth y F)
    (hy : F y ≠ 0) : ∀ᶠ q in 𝓝 y, F q ≠ 0 := by
  obtain ⟨f, hf, hFf⟩ := hF
  have hys : y ∈ (arakelovGreenPoleChart C σ hSmooth y).source :=
    complexFibreLineFrameChart_mem_source C σ hSmooth _ _
  have hc : ContinuousAt (fun q => f (arakelovGreenPoleChart C σ hSmooth y q)) y :=
    hf.continuousAt.comp ((arakelovGreenPoleChart C σ hSmooth y).continuousAt hys)
  have hf0 : f (arakelovGreenPoleChart C σ hSmooth y y) ≠ 0 := by
    rwa [← M5ceChartAnalyticAt.apply_self hFf]
  filter_upwards [hFf, hc.eventually_ne hf0] with q hq hq'
  rw [hq]; exact hq'

/-- **`log ‖F‖` is harmonic near a point where the chart-holomorphic `F` does not vanish.** -/
theorem m5ce_logNorm_harmonic_of_chartAnalyticAt
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    {y : ComplexRationalPoint C σ} {F : ComplexRationalPoint C σ → ℂ}
    (hF : M5ceChartAnalyticAt C σ hSmooth y F) (hy : F y ≠ 0)
    (S : Set (ComplexRationalPoint C σ)) (hS : IsOpen S) (hyS : y ∈ S) :
    ∃ (H : complexFibreSmoothScalarSubmodule C σ hSmooth) (W : Set (ComplexRationalPoint C σ)),
      IsOpen W ∧ y ∈ W ∧ W ⊆ S ∧ W ⊆ (arakelovGreenPoleChart C σ hSmooth y).source ∧
      (∀ q, (H.val q).im = 0) ∧
      (∀ q ∈ W, (H.val q).re = Real.log ‖F q‖) ∧
      ∀ q ∈ W, (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A H).val q = 0 := by
  obtain ⟨g, hg, hFg⟩ := hF
  set Φ := arakelovGreenPoleChart C σ hSmooth y
  have hys : y ∈ Φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth _ _
  have hg0 : g (Φ y) ≠ 0 := by rwa [← M5ceChartAnalyticAt.apply_self hFg]
  obtain ⟨O1, hO1, hO1o, hzO1⟩ := eventually_nhds_iff.mp
    (hg.eventually_analyticAt.and (hg.continuousAt.eventually_ne hg0))
  obtain ⟨N1, hN1, hN1o, hyN1⟩ := eventually_nhds_iff.mp (hFg.and (hS.mem_nhds hyS))
  let T := O1 ∩ (Φ.target ∩ Φ.symm ⁻¹' N1)
  have hTo : IsOpen T := hO1o.inter (Φ.isOpen_inter_preimage_symm hN1o)
  have hyT : Φ y ∈ T := ⟨hzO1, Φ.map_source hys, by
    change Φ.symm (Φ y) ∈ N1; rw [Φ.left_inv hys]; exact hyN1⟩
  obtain ⟨H, W, hWo, hyW, hWs, hWT, hHre, hHval, hLF⟩ :=
    arakelovChartLogNorm_harmonicExtension C σ hSmooth A y T hTo (fun z hz => hz.2.1) hyT g
      (fun z hz => (hO1 z hz.1).1) (fun z hz => (hO1 z hz.1).2)
  have hWN : ∀ q ∈ W, q ∈ N1 := fun q hq => by
    have h := (hWT q hq).2.2
    change Φ.symm (Φ q) ∈ N1 at h
    rwa [Φ.left_inv (hWs hq)] at h
  refine ⟨H, W, hWo, hyW, fun q hq => (hN1 q (hWN q hq)).2, hWs, hHre, fun q hq => ?_, hLF⟩
  rw [hHval q hq, (hN1 q (hWN q hq)).1]

/-- The point evaluation at `q` of a regular function on an open `V` of `X_σ` (`0` off `V`). -/
def m5cePointEval (V : (complexFibre C σ).Opens) (T : Γ(complexFibre C σ, V))
    (q : ComplexRationalPoint C σ) : ℂ :=
  if h : q.val default ∈ V then
    actualPointEvaluation q.val V (by
      rintro _ ⟨u, rfl⟩
      rw [Subsingleton.elim u default]
      exact h) T
  else 0

theorem m5cePointEval_of_mem (V : (complexFibre C σ).Opens) (T : Γ(complexFibre C σ, V))
    (q : ComplexRationalPoint C σ) (h : q.val default ∈ V)
    (hr : Set.range q.val ⊆ (V : Set (complexFibre C σ))) :
    m5cePointEval V T q = actualPointEvaluation q.val V hr T := by
  unfold m5cePointEval
  rw [dif_pos h]

theorem m5cePointEval_eq_sectionEvaluation (V : (complexFibre C σ).Opens)
    (T : Γ(complexFibre C σ, V)) (q : ComplexRationalPoint C σ) (h : q.val default ∈ V) :
    m5cePointEval V T q = AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
      (complexRationalPointLift C σ V q h) T := by
  unfold m5cePointEval
  rw [dif_pos h]
  exact arakelovActualPointEvaluation_eq (complexFibreMap C σ) V _ q.val
    (congrArg Subtype.val (complexRationalPointLift_inclusion C σ V q h)) _ T

/-- **Point evaluations of a regular function on `X_σ` are chart-holomorphic.** -/
theorem m5ce_chartAnalyticAt_pointEval (V : (complexFibre C σ).Opens)
    (T : Γ(complexFibre C σ, V)) (y : ComplexRationalPoint C σ) (hy : y.val default ∈ V) :
    M5ceChartAnalyticAt C σ hSmooth y (m5cePointEval V T) := by
  set Φ := arakelovGreenPoleChart C σ hSmooth y
  let T0 := (complexFibreOpenLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
    (complexFibreAlgebraicOpenPreimage C σ V) (complexFibreCanonicalUnitFrameChart C σ y)).target
  have hT0 : T0 = Φ.target ∩ Φ.symm ⁻¹' {q | q.val default ∈ V} := rfl
  have hT0o : IsOpen T0 := (complexFibreOpenLineFrameChart C σ hSmooth _ _ _).open_target
  have hys : y ∈ Φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth _ _
  have hyT0 : Φ y ∈ T0 := by
    rw [hT0]
    refine ⟨Φ.map_source hys, ?_⟩
    change (Φ.symm (Φ y)).val default ∈ V
    rw [Φ.left_inv hys]; exact hy
  refine ⟨arakelovStructureSectionChartCoefficient C σ hSmooth y V T,
    arakelovStructureSection_chartCoefficient_analyticOnNhd C σ hSmooth y V T _ hyT0, ?_⟩
  filter_upwards [(Φ.isOpen_inter_preimage hT0o).mem_nhds ⟨hys, hyT0⟩] with q hq
  have hqV : q.val default ∈ V := by
    have h := hq.2
    rw [Set.mem_preimage, hT0] at h
    have h2 := h.2
    change (Φ.symm (Φ q)).val default ∈ V at h2
    rwa [Φ.left_inv hq.1] at h2
  rw [m5cePointEval_eq_sectionEvaluation V T q hqV,
    arakelovStructureSection_chartCoefficient_apply C σ hSmooth y V T (Φ q) hq.2
      (complexRationalPointLift C σ V q hqV)
      (by rw [complexRationalPointLift_inclusion, Φ.left_inv hq.1])]

/-- The value at `q` of a regular function on an open `U` of `X` (`0` if the centre is not in
`U`). -/
def m5ceValue (U : C.X.Opens) (b : Γ(C.X, U)) (q : ComplexRationalPoint C σ) : ℂ :=
  if h : arakelovComplexPointCenter C σ q ∈ U then
    arakelovComplexPointValue C σ q (C.X.presheaf.germ U _ h b)
  else 0

theorem m5ceValue_of_mem (U : C.X.Opens) (b : Γ(C.X, U)) (q : ComplexRationalPoint C σ)
    (h : arakelovComplexPointCenter C σ q ∈ U) :
    m5ceValue U b q = arakelovComplexPointValue C σ q (C.X.presheaf.germ U _ h b) := by
  unfold m5ceValue
  rw [dif_pos h]

/-- **Values of a regular function on `X` are chart-holomorphic.** -/
theorem m5ce_chartAnalyticAt_value (U : C.X.Opens) (b : Γ(C.X, U)) (y : ComplexRationalPoint C σ)
    (hy : arakelovComplexPointCenter C σ y ∈ U) :
    M5ceChartAnalyticAt C σ hSmooth y (m5ceValue U b) := by
  set Φ := arakelovGreenPoleChart C σ hSmooth y
  have hys : y ∈ Φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth _ _
  have hyD := (arakelovPullbackChartDomain_mem_iff C σ hSmooth y y U hys).mpr hy
  refine ⟨arakelovPullbackChartCoefficient C σ hSmooth y U b,
    arakelovStructureSection_chartCoefficient_analyticOnNhd C σ hSmooth y _ _ _ hyD, ?_⟩
  filter_upwards [(Φ.isOpen_inter_preimage
    (arakelovPullbackChartDomain_isOpen C σ hSmooth y U)).mem_nhds ⟨hys, hyD⟩] with q hq
  have hqU := (arakelovPullbackChartDomain_mem_iff C σ hSmooth y q U hq.1).mp hq.2
  rw [m5ceValue_of_mem U b q hqU]
  exact arakelovValue_eq_chartCoefficient C σ hSmooth y U b q hqU hq.1

end ChartAnalytic

end ArithCoh.Faltings.RR
