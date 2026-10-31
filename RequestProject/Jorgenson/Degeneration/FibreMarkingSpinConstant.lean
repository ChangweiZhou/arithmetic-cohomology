module

public import RequestProject.Jorgenson.ForwardJorgensonThetaBridge
public import RequestProject.Jorgenson.Surface.AtlasScalar

/-!
# The spin quadratic form of `spinCocycle Q` is computed with `h ≡ 1`

`ArithCoh.Theta.spinQuadratic S c hc γ` uses the *chosen* isomorphism `hc.choose : L ⊗ L ≅ K`.
For `c = spinCocycle Q` and `hc = spinData_spinCocycle Q` that choice is opaque. Here we prove,
on a compact preconnected surface, that every such `h` is a nonzero constant on the chart
targets (its chart pieces glue to a global holomorphic function, constant by the maximum
principle `MDifferentiable.exists_eq_const_of_compactSpace`), and that the periodicity of the
square-root lift does not see a nonzero constant. Hence

* `spinQuadratic_spinCocycle_eq_one`:
  `spinQuadratic S (spinCocycle Q) (spinData_spinCocycle Q) γ =
    spinQuadraticOf S (spinCocycle Q) (fun _ _ => 1) γ`.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ComplexOrder Manifold

namespace ArithCoh.Jorgenson.Degeneration.FibreMarking

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.ThetaBridge

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-! ### Scaling the isomorphism by a constant -/

/-- Periodicity of the square-root lift only reads `h` along the loop. -/
theorem spinLiftPeriodic_congr (c : ArithCoh.Theta.LineCocycle S) {h h' : S.ι → ℂ → ℂ}
    (γ : ArithCoh.Theta.ImmersedLoop S)
    (hh : ∀ i z, z ∈ (S.chart i).target → h i z = h' i z) :
    ArithCoh.Theta.SpinLiftPeriodic S c h γ ↔ ArithCoh.Theta.SpinLiftPeriodic S c h' γ := by
  have key : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      h (γ.chain.index k) (γ.chain.curve k t) = h' (γ.chain.index k) (γ.chain.curve k t) :=
    fun k t ht => hh _ _ (γ.chain.mem k (by rwa [uIcc_of_le zero_le_one]))
  constructor
  · rintro ⟨u, hu, hpos, hj, hs⟩
    exact ⟨u, hu, fun k t ht => by rw [← key k t ht]; exact hpos k t ht, hj, hs⟩
  · rintro ⟨u, hu, hpos, hj, hs⟩
    exact ⟨u, hu, fun k t ht => by rw [key k t ht]; exact hpos k t ht, hj, hs⟩

/-- Multiplying a lift by a nonzero constant. -/
theorem spinLiftPeriodic_mul_sq (c : ArithCoh.Theta.LineCocycle S) (a s : ℂ) (hs : s ≠ 0)
    (γ : ArithCoh.Theta.ImmersedLoop S)
    (h : ArithCoh.Theta.SpinLiftPeriodic S c (fun _ _ => a) γ) :
    ArithCoh.Theta.SpinLiftPeriodic S c (fun _ _ => a * s ^ 2) γ := by
  obtain ⟨u, hu, hpos, hj, hseam⟩ := h
  refine ⟨fun k t => u k t / s, fun k => (hu k).div_const s, fun k t ht => ?_, fun k => ?_, ?_⟩
  · have e : a * s ^ 2 * (u k t / s) ^ 2 * deriv (γ.chain.curve k) t =
        a * u k t ^ 2 * deriv (γ.chain.curve k) t := by
      field_simp
    rw [e]
    exact hpos k t ht
  · simp only
    rw [hj k, mul_div_assoc]
  · simp only
    rw [hseam, mul_div_assoc]

/-- For nonzero constants the periodicity does not depend on the constant. -/
theorem spinLiftPeriodic_const_iff (c : ArithCoh.Theta.LineCocycle S) {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (γ : ArithCoh.Theta.ImmersedLoop S) :
    ArithCoh.Theta.SpinLiftPeriodic S c (fun _ _ => a) γ ↔
      ArithCoh.Theta.SpinLiftPeriodic S c (fun _ _ => b) γ := by
  have aux : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 →
      ArithCoh.Theta.SpinLiftPeriodic S c (fun _ _ => a) γ →
        ArithCoh.Theta.SpinLiftPeriodic S c (fun _ _ => b) γ := by
    intro a b ha hb h
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b / a) (n := 2) (by norm_num)
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hs
      exact div_ne_zero hb ha hs.symm
    have e : a * s ^ 2 = b := by rw [hs]; field_simp
    have := spinLiftPeriodic_mul_sq c a s hs0 γ h
    rwa [e] at this
  exact ⟨aux ha hb, aux hb ha⟩

/-! ### The chosen isomorphism is constant -/

variable [CompactSpace M] [T2Space M]

/-- The chart pieces of the chosen `h` agree across every transition. -/
theorem spinData_choose_transition (Q : SpinAtlas S) (i j : S.ι) {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    (spinData_spinCocycle Q).choose i z =
      (spinData_spinCocycle Q).choose j (transition S.chart i j z) := by
  have hrel := (spinData_spinCocycle Q).choose_spec.2 i j z hz
  set x := (S.chart i).symm z with hx
  have hxi : x ∈ (S.chart i).source := (S.chart i).map_target hz.1
  have hxj : x ∈ (S.chart j).source := hz.2
  have hc : (spinCocycle Q).coeff i j z = Q.change j i x := spinLineCoeff_of_mem Q i j hz
  have hK : (ArithCoh.Theta.canonicalCocycle S).coeff i j z = Q.change j i x ^ 2 := by
    rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem S hz, Q.square j i x ⟨hxj, hxi⟩,
      hx, (S.chart i).right_inv hz.1]
  have hne : Q.change j i x ≠ 0 := by
    intro h0
    have h1 := Q.comp j i j x ⟨⟨hxj, hxi⟩, hxj⟩
    rw [h0, mul_zero, Q.self j x hxj] at h1
    exact zero_ne_one h1
  rw [hc, hK, mul_comm] at hrel
  exact mul_left_cancel₀ (pow_ne_zero 2 hne) hrel

/-- **Maximum principle.** On a compact preconnected surface the chosen `h` is constant on the
chart targets. -/
theorem spinData_choose_const [PreconnectedSpace M] (Q : SpinAtlas S) :
    ∃ c₀ : ℂ, ∀ i z, z ∈ (S.chart i).target → (spinData_spinCocycle Q).choose i z = c₀ := by
  classical
  set h := (spinData_spinCocycle Q).choose with hh
  have hhol : ∀ i, DifferentiableOn ℂ (h i) (S.chart i).target := fun i =>
    ((spinData_spinCocycle Q).choose_spec.1 i).1
  letI : ChartedSpace ℂ M := ArithCoh.Archimedean.AtlasPort.scalarChartedSpace S.chart S.cover
  haveI : IsManifold (modelWithCornersSelf ℂ ℂ) 1 M := by
    apply isManifold_of_contDiffOn (modelWithCornersSelf ℂ ℂ) 1 M
    rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id_eq, Set.range_id,
      Set.inter_univ, id_eq] using
      (ArithCoh.Archimedean.AtlasPort.analyticOnNhd_of_mem_complexGroupoid
        (S.holo i j)).contDiffOn_of_completeSpace (n := 1)
  let idx : M → S.ι := fun p => (S.cover p).choose
  have hidx : ∀ p, p ∈ (S.chart (idx p)).source := fun p => (S.cover p).choose_spec
  let f : M → ℂ := fun p => h (idx p) (S.chart (idx p) p)
  have key : ∀ i q, q ∈ (S.chart i).source → f q = h i (S.chart i q) := by
    intro i q hq
    have hz : S.chart (idx q) q ∈ (transition S.chart (idx q) i).source := by
      refine ⟨(S.chart (idx q)).map_source (hidx q), ?_⟩
      change (S.chart (idx q)).symm (S.chart (idx q) q) ∈ (S.chart i).source
      rw [(S.chart (idx q)).left_inv (hidx q)]
      exact hq
    have h2 : h (idx q) (S.chart (idx q) q) =
        h i (transition S.chart (idx q) i (S.chart (idx q) q)) :=
      spinData_choose_transition Q (idx q) i hz
    refine h2.trans ?_
    change h i (S.chart i ((S.chart (idx q)).symm (S.chart (idx q) q))) = _
    rw [(S.chart (idx q)).left_inv (hidx q)]
  have hf : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f := by
    intro p
    let φ := S.chart (idx p)
    have hp : p ∈ φ.source := hidx p
    have hdiff : DifferentiableAt ℂ (h (idx p)) (φ p) :=
      (hhol (idx p)).differentiableAt (φ.open_target.mem_nhds (φ.map_source hp))
    have hev : (fun w => f (φ.symm w)) =ᶠ[𝓝 (φ p)] h (idx p) := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hp)] with w hw
      rw [key (idx p) (φ.symm w) (φ.map_target hw), φ.right_inv hw]
    have hcont : ContinuousAt f p := by
      have h1 : ContinuousAt (fun q => h (idx p) (φ q)) p :=
        hdiff.continuousAt.comp (φ.continuousAt hp)
      refine h1.congr ?_
      filter_upwards [φ.open_source.mem_nhds hp] with q hq
      exact (key (idx p) q hq).symm
    refine (mdifferentiableAt_iff (I := modelWithCornersSelf ℂ ℂ)
      (I' := modelWithCornersSelf ℂ ℂ) f p).mpr ⟨hcont, ?_⟩
    change DifferentiableWithinAt ℂ (fun w => f (φ.symm w)) (Set.range (id : ℂ → ℂ)) (φ p)
    exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt
  obtain ⟨c₀, hc₀⟩ := hf.exists_eq_const_of_compactSpace
  refine ⟨c₀, fun i z hz => ?_⟩
  have hq : (S.chart i).symm z ∈ (S.chart i).source := (S.chart i).map_target hz
  have h1 := key i _ hq
  rw [hc₀, (S.chart i).right_inv hz] at h1
  exact h1.symm

/-- **The spin quadratic form of `spinCocycle Q` is computed with `h ≡ 1`.** -/
theorem spinQuadratic_spinCocycle_eq_one [PreconnectedSpace M] (Q : SpinAtlas S)
    (γ : ArithCoh.Theta.ImmersedLoop S) :
    ArithCoh.Theta.spinQuadratic S (spinCocycle Q) (spinData_spinCocycle Q) γ =
      ArithCoh.Theta.spinQuadraticOf S (spinCocycle Q) (fun _ _ => 1) γ := by
  obtain ⟨c₀, hc₀⟩ := spinData_choose_const Q
  have hmem : γ.chain.curve 0 0 ∈ (S.chart (γ.chain.index 0)).target :=
    γ.chain.mem 0 (by simp)
  have hne : c₀ ≠ 0 := by
    rw [← hc₀ _ _ hmem]
    exact ((spinData_spinCocycle Q).choose_spec.1 _).2 _ hmem
  have hiff : ArithCoh.Theta.SpinLiftPeriodic S (spinCocycle Q)
      (spinData_spinCocycle Q).choose γ ↔
      ArithCoh.Theta.SpinLiftPeriodic S (spinCocycle Q) (fun _ _ => 1) γ :=
    (spinLiftPeriodic_congr _ γ hc₀).trans (spinLiftPeriodic_const_iff _ hne one_ne_zero γ)
  unfold ArithCoh.Theta.spinQuadratic ArithCoh.Theta.spinQuadraticOf
  classical
  exact if_congr hiff rfl rfl

end ArithCoh.Jorgenson.Degeneration.FibreMarking
