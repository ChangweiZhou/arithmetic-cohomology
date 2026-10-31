module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRPrincipalKer

/-!
# `Ω(D)` is the annihilator of the obstructions

For an effective divisor `D` with point charts, a holomorphic one-form `θ` satisfies
`Ob(c)(θ) = 0` for all `c` iff `θ` vanishes to order `≥ D(a)` at every `a ∈ supp D`
(`complexFibreRRObstruction_eq_zero_iff`), i.e. iff `θ ∈ Ω(D)`. Hence
`complexFibreRRObstructionCoannihilatorEquiv : (range Ob).dualCoannihilator ≃ₗ Ω(D)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance analyticRROmegaPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable {D : ComplexFibreAnalyticDivisor C σ} (hD : ∀ q, 0 ≤ D q)
  (dat : ComplexFibreRRPointCharts C σ hSmooth D.support)

theorem complexFibreRRTail_zero_coeff (z₀ : ℂ) (m : ℕ) :
    complexFibreRRTail z₀ m 0 = fun _ => 0 := by
  funext w
  simp [complexFibreRRTail]

open Classical in
theorem complexFibreRRTail_single (z₀ : ℂ) (m : ℕ) (k : Fin m) (w : ℂ) :
    complexFibreRRTail z₀ m (Pi.single k 1) w = (w - z₀) ^ (k : ℕ) * ((w - z₀) ^ m)⁻¹ := by
  simp only [complexFibreRRTail]
  rw [Finset.sum_eq_single k (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
    (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, one_mul]

include hD in
/-- **The obstructions detect the vanishing orders.** -/
theorem complexFibreRRObstruction_eq_zero_iff (θ : Forms) :
    (∀ c, complexFibreRRObstruction dat c θ = 0) ↔
      ∀ a : D.support, ((D a.val : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (θ.val (dat.chart a.val)) (dat.centre a.val) := by
  classical
  have hθa : ∀ a : D.support, ∀ w ∈ Metric.ball (dat.centre a.val) (dat.rad a.val),
      AnalyticAt ℂ (θ.val (dat.chart a.val)) w := fun a w hw =>
    θ.property.1 _ w (dat.ball_sub_target a.val hw)
  constructor
  · intro h a
    have hcen := Metric.mem_ball_self (x := dat.centre a.val) (dat.rad_pos a.val)
    let F : ℂ → ℂ := fun w => θ.val (dat.chart a.val) w * ((w - dat.centre a.val) ^ (D a.val).toNat)⁻¹
    have hFan : ∀ w ∈ Metric.ball (dat.centre a.val) (dat.rad a.val), w ≠ dat.centre a.val →
        AnalyticAt ℂ F w := fun w hw hwz =>
      (hθa a w hw).mul (((analyticAt_id.sub analyticAt_const).pow _).inv
        (pow_ne_zero _ (sub_ne_zero.mpr hwz)))
    have hFm : MeromorphicAt F (dat.centre a.val) :=
      (hθa a _ hcen).meromorphicAt.mul (by fun_prop)
    have hFo := complexFibreRR_order_analytic_mul_inv_pow (hθa a _ hcen) (D a.val).toNat
    have hint : ∀ n < (D a.val).toNat, (∫ w, localDbar (dat.cutoff a.val) w *
        ((w - dat.centre a.val) ^ n * F w)) = 0 := by
      intro n hn
      have h1 := h ((Pi.single ⟨a, ⟨n, hn⟩⟩ 1 : ComplexFibreRRIndex D → ℂ))
      rw [complexFibreRRObstruction_apply, Finset.sum_eq_single a] at h1
      · have htl : ∀ w, complexFibreRRTailAt dat
            ((Pi.single ⟨a, ⟨n, hn⟩⟩ 1 : ComplexFibreRRIndex D → ℂ)) a w =
            (w - dat.centre a.val) ^ n * ((w - dat.centre a.val) ^ (D a.val).toNat)⁻¹ := by
          intro w
          have hc : (fun k => ((Pi.single ⟨a, ⟨n, hn⟩⟩ 1 : ComplexFibreRRIndex D → ℂ))
              ⟨a, k⟩) = (Pi.single ⟨n, hn⟩ 1 : Fin (D a.val).toNat → ℂ) := by
            funext k
            by_cases hk : k = ⟨n, hn⟩
            · subst hk
              simp
            · rw [Pi.single_eq_of_ne (fun h => hk (by cases h; rfl)), Pi.single_eq_of_ne hk]
          rw [complexFibreRRTailAt, hc, complexFibreRRTail_single]
        rw [← h1]
        congr 1
        funext w
        rw [htl]
        ring
      · intro b _ hb
        have hc : (fun k => ((Pi.single ⟨a, ⟨n, hn⟩⟩ 1 : ComplexFibreRRIndex D → ℂ))
            ⟨b, k⟩) = 0 := by
          funext k
          exact Pi.single_eq_of_ne (fun h => hb (by cases h; rfl)) _
        have : complexFibreRRTailAt dat
            ((Pi.single ⟨a, ⟨n, hn⟩⟩ 1 : ComplexFibreRRIndex D → ℂ)) b = fun _ => 0 := by
          rw [complexFibreRRTailAt, hc, complexFibreRRTail_zero_coeff]
        simp only [this, zero_mul, mul_zero, integral_zero]
      · intro hn'
        exact absurd (Finset.mem_univ a) hn'
    have hFo' := complexFibreRR_order_nonneg_of_integrals (dat.cutoff a.val) hcen
      (dat.cutoff_eq_one_centre a.val) hFan hFm _ hFo hint
    have heq : θ.val (dat.chart a.val) =ᶠ[𝓝[≠] dat.centre a.val]
        (fun w : ℂ => (w - dat.centre a.val) ^ (D a.val).toNat) * F := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hd : (w - dat.centre a.val) ^ (D a.val).toNat ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw)
      change _ = (w - dat.centre a.val) ^ (D a.val).toNat *
        (θ.val (dat.chart a.val) w * ((w - dat.centre a.val) ^ (D a.val).toNat)⁻¹)
      field_simp
    rw [meromorphicOrderAt_congr heq, meromorphicOrderAt_mul (by fun_prop) hFm,
      complexFibreRR_order_sub_pow, complexFibreRR_toNat_eq hD]
    calc ((D a.val : ℤ) : WithTop ℤ) = ((D a.val : ℤ) : WithTop ℤ) + 0 := (add_zero _).symm
      _ ≤ _ := add_le_add_right hFo' _
  · intro h c
    rw [complexFibreRRObstruction_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hcen := Metric.mem_ball_self (x := dat.centre a.val) (dat.rad_pos a.val)
    let F : ℂ → ℂ := fun w => complexFibreRRTailAt dat c a w * θ.val (dat.chart a.val) w
    have hFan : ∀ w ∈ Metric.ball (dat.centre a.val) (dat.rad a.val), w ≠ dat.centre a.val →
        AnalyticAt ℂ F w := fun w hw hwz =>
      (complexFibreRRTailAt_analyticAt dat c a hwz).mul (hθa a w hw)
    have htm := complexFibreRRTail_meromorphicAt (dat.centre a.val) (D a.val).toNat
      (fun k => c ⟨a, k⟩)
    have hFm : MeromorphicAt F (dat.centre a.val) := htm.mul (hθa a _ hcen).meromorphicAt
    have hFo : 0 ≤ meromorphicOrderAt F (dat.centre a.val) := by
      change 0 ≤ meromorphicOrderAt ((complexFibreRRTail (dat.centre a.val) (D a.val).toNat
        (fun k => c ⟨a, k⟩)) * θ.val (dat.chart a.val)) _
      rw [meromorphicOrderAt_mul htm (hθa a _ hcen).meromorphicAt]
      have h1 := complexFibreRRTail_order (dat.centre a.val) (D a.val).toNat (fun k => c ⟨a, k⟩)
      have h2 := h a
      rw [← complexFibreRR_toNat_eq hD] at h2
      calc (0 : WithTop ℤ) = ((-((D a.val).toNat : ℤ) : ℤ) : WithTop ℤ) +
            (((D a.val).toNat : ℤ) : WithTop ℤ) := by rw [← WithTop.coe_add]; simp
        _ ≤ _ := add_le_add h1 h2
    obtain ⟨G, hG, hGF⟩ := complexFibreRR_removable Metric.isOpen_ball hcen hFan hFm hFo
    change (∫ w, localDbar (dat.cutoff a.val) w * F w) = 0
    rw [complexFibreRR_cutoff_integrand_congr _ (dat.cutoff_eq_one_centre _)
      (G := G) (fun w hw hwz => (hGF w hw hwz).symm)]
    exact complexFibreRR_cutoff_integral_analytic _ hG

include hD in
/-- Membership in `Ω(D)` for an effective `D`. -/
theorem complexFibreAnalyticOmega_mem_iff (θ : I → ℂ → ℂ) :
    θ ∈ complexFibreAnalyticOmegaSubmodule C σ hSmooth D ↔
      ∃ hθ : θ ∈ complexFibreUnitCorrectedHolomorphicOneFormSubmodule C σ hSmooth,
        ∀ a : D.support, ((D a.val : ℤ) : WithTop ℤ) ≤
          meromorphicOrderAt (θ (dat.chart a.val)) (dat.centre a.val) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have han : ∀ j z, z ∈ (φ j).target → AnalyticAt ℂ (θ j) z := by
      intro j z hz
      by_cases hD0 : D ((φ j).symm z) = 0
      · exact h1 j z hz hD0
      · obtain ⟨hv, hm, ho⟩ := h2 j z hz hD0
        obtain ⟨V, hVsub, hVo, hzV⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
          (complexFibreRR_eventually_ne_not_mem (S := D.support) hz))
        have hpos : 0 < meromorphicOrderAt (θ j) z := by
          refine lt_of_lt_of_le ?_ ho
          have : 0 < D ((φ j).symm z) := lt_of_le_of_ne (hD _) (Ne.symm hD0)
          exact_mod_cast this
        refine complexFibreRR_analyticAt_of_order_pos hVo hzV (fun w hw hwz => ?_) hm hpos hv
        have hw' := hVsub hw hwz
        exact h1 j w hw'.1 (Finsupp.notMem_support_iff.mp hw'.2)
    refine ⟨⟨fun j z hz => han j z hz, h3, h4⟩, fun a => ?_⟩
    have hDa : D ((φ (dat.chart a.val)).symm (dat.centre a.val)) ≠ 0 := by
      rw [ComplexFibreRRPointCharts.centre, (φ (dat.chart a.val)).left_inv (dat.mem a.val)]
      exact Finsupp.mem_support_iff.mp a.property
    have := (h2 _ _ (dat.centre_mem_target a.val) hDa).2.2
    rwa [ComplexFibreRRPointCharts.centre, (φ (dat.chart a.val)).left_inv (dat.mem a.val)] at this
  · rintro ⟨hθ, hord⟩
    refine ⟨fun j z hz _ => hθ.1 j z hz, fun j z hz hD0 => ?_, hθ.2.1, hθ.2.2⟩
    have hS : (φ j).symm z ∈ D.support := Finsupp.mem_support_iff.mpr hD0
    set a : D.support := ⟨(φ j).symm z, hS⟩
    have hzT : z ∈ ((φ j).symm.trans (φ (dat.chart a.val))).source := ⟨hz, dat.mem a.val⟩
    have hT := complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O j _ z hzT
    have htr := complexFibreRR_order_transfer (Fi := θ (dat.chart a.val)) (Fj := θ j)
      (A := deriv ((φ j).symm.trans (φ (dat.chart a.val)))) hzT
      ((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O j _).deriv z hzT)
      (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth O j _ hzT)
      (fun w hw => by rw [hθ.2.1 j _ w hw]; ring)
    have hoj : ((D ((φ j).symm z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (θ j) z := by
      rw [htr.1]
      exact hord a
    refine ⟨?_, (hθ.1 j z hz).meromorphicAt, hoj⟩
    refine complexFibreRR_value_zero_of_order_pos (hθ.1 j z hz) (lt_of_lt_of_le ?_ hoj)
    have : 0 < D ((φ j).symm z) := lt_of_le_of_ne (hD _) (Ne.symm hD0)
    exact_mod_cast this

include hD in
theorem complexFibreRR_coann_mem
    (θ : (LinearMap.range (complexFibreRRObstruction dat)).dualCoannihilator) :
    θ.val.val ∈ complexFibreAnalyticOmegaSubmodule C σ hSmooth D :=
  (complexFibreAnalyticOmega_mem_iff hD dat _).mpr
    ⟨θ.val.property, (complexFibreRRObstruction_eq_zero_iff hD dat θ.val).mp (fun c =>
      (Submodule.mem_dualCoannihilator _).mp θ.property _ ⟨c, rfl⟩)⟩

include hD in
/-- The inclusion of the coannihilator into `Ω(D)`. -/
def complexFibreRRCoannToOmega :
    (LinearMap.range (complexFibreRRObstruction dat)).dualCoannihilator →ₗ[ℂ]
      complexFibreAnalyticOmegaSubmodule C σ hSmooth D where
  toFun θ := ⟨θ.val.val, complexFibreRR_coann_mem hD dat θ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hD in
theorem complexFibreRRCoannToOmega_bijective :
    Function.Bijective (complexFibreRRCoannToOmega hD dat) := by
  constructor
  · intro θ θ' h
    have h' : θ.val.val = θ'.val.val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  · intro η
    obtain ⟨hθ, hord⟩ := (complexFibreAnalyticOmega_mem_iff hD dat η.val).mp η.property
    refine ⟨⟨⟨η.val, hθ⟩, (Submodule.mem_dualCoannihilator _).mpr ?_⟩, Subtype.ext rfl⟩
    rintro _ ⟨c, rfl⟩
    exact (complexFibreRRObstruction_eq_zero_iff hD dat ⟨η.val, hθ⟩).mpr hord c

include hD in
/-- **`Ω(D) ≅ (range Ob)^⊥`.** -/
def complexFibreRRObstructionCoannihilatorEquiv :
    (LinearMap.range (complexFibreRRObstruction dat)).dualCoannihilator ≃ₗ[ℂ]
      complexFibreAnalyticOmegaSubmodule C σ hSmooth D :=
  LinearEquiv.ofBijective _ (complexFibreRRCoannToOmega_bijective hD dat)

end ArithCoh.Archimedean
