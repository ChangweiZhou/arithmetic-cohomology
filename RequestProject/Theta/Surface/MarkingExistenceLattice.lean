module

public import RequestProject.Theta.Surface.MarkingExistenceReduction
public import RequestProject.Theta.Surface.MarkingChainNondeg
public import RequestProject.Theta.Surface.DolbeaultReduction
public import RequestProject.Theta.Surface.AbelJacobi
public import RequestProject.Theta.Surface.FiniteDimensional
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# T6 / L1: the loop-period group, and D4 for non-degenerate chain markings

* **D4 for non-degenerate markings.** `ChainMarking.realPeriods_injective` (from (β)) and
  `NondegChainMarking.realPeriods_surjective` (dimension count, `card κ = genus`):
  `NondegChainMarking.deRhamPeriodsExistSmooth`, i.e. closed `C^∞` (even `C^ω`) real forms with
  arbitrary prescribed `a`/`b` periods exist; they are `Re (f dz)`. For a symplectic marking with
  `GenusEqMarkingCard`: `deRhamPeriodsExistSmooth_of_genusEqMarkingCard`.
* **L1, real half (rank ≥ 2g).** `eq_zero_of_re_loopPeriods`: on a compact connected surface, a
  holomorphic form whose loop periods all have zero real part vanishes (its real potential
  `rePotential` is well defined, locally `Re` of a holomorphic primitive, hence constant by the
  maximum principle). Hence `span_ℝ Λ` is the whole dual (`loopPeriodsVec_span_eq_top`).
* **L1 from discreteness.** `LoopPeriodsDiscrete S` (no non-zero loop period is uniformly small on
  the standard basis of `holForms S`) implies `LoopLatticeRank S`
  (`loopLatticeRank_of_discrete`), via Mathlib's `ZLattice` rank theorem.
-/

@[expose] public noncomputable section

open Set Complex Filter Metric
open scoped Topology ComplexConjugate
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-! ### D4 for non-degenerate chain markings -/

namespace ChainMarking

/-- The real-period map `ω ↦ (Re Aᵢ ω, Re Bᵢ ω)` of a chain marking. -/
def realPeriods (m : ChainMarking S κ) : holForms S →ₗ[ℝ] (κ ⊕ κ → ℝ) :=
  LinearMap.pi (Sum.elim (fun i => Complex.reLm ∘ₗ (m.A i).restrictScalars ℝ)
    (fun i => Complex.reLm ∘ₗ (m.B i).restrictScalars ℝ))

theorem realPeriods_injective [CompactSpace M] [T2Space M] (m : ChainMarking S κ) :
    Function.Injective m.realPeriods := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have hA : ∀ i, m.A i f = (((m.A i f).im : ℝ) : ℂ) * I := fun i => by
    have h0 : (m.A i f).re = 0 := congrFun hf (Sum.inl i)
    apply Complex.ext <;> simp [h0]
  have hB : ∀ i, m.B i f = (((m.B i f).im : ℝ) : ℂ) * I := fun i => by
    have h0 : (m.B i f).re = 0 := congrFun hf (Sum.inr i)
    apply Complex.ext <;> simp [h0]
  obtain ⟨P⟩ := exists_chartPartition S
  refine eq_zero_of_formInner_self_eq_zero S P ?_
  rw [m.inner_eq P f f]
  have hterm : ∀ i, chainIntegral S (m.a i) f * (starRingEnd ℂ) (chainIntegral S (m.b i) f) -
      chainIntegral S (m.b i) f * (starRingEnd ℂ) (chainIntegral S (m.a i) f) = 0 := fun i => by
    change m.A i f * (starRingEnd ℂ) (m.B i f) - m.B i f * (starRingEnd ℂ) (m.A i f) = 0
    rw [hA i, hB i]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp [hterm]

/-- **D4 output for a chain marking.** -/
def DeRhamPeriodsExistSmooth (m : ChainMarking S κ) : Prop :=
  ∀ u v : κ → ℝ, ∃ α : SmoothRealForm S, α.IsClosedForm ∧
    ∀ i, α.chainPeriod (m.a i).chain = u i ∧ α.chainPeriod (m.b i).chain = v i

end ChainMarking

theorem NondegChainMarking.realPeriods_surjective [CompactSpace M] [T2Space M]
    (m : NondegChainMarking S κ) : Function.Surjective m.toChainMarking.realPeriods := by
  haveI := holForms_finiteDimensional (S := S)
  haveI : FiniteDimensional ℝ (holForms S) := Module.Finite.trans ℂ (holForms S)
  have h : Module.finrank ℝ (holForms S) = Module.finrank ℝ (κ ⊕ κ → ℝ) := by
    rw [finrank_real_of_complex, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      m.card_eq_genus, genus]
    ring
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1
    m.toChainMarking.realPeriods_injective

/-- **D4 for the non-degenerate chain marking (T6a)**: closed real forms (real parts of
holomorphic forms) with arbitrary prescribed periods. -/
theorem NondegChainMarking.deRhamPeriodsExistSmooth [CompactSpace M] [T2Space M]
    (m : NondegChainMarking S κ) : m.toChainMarking.DeRhamPeriodsExistSmooth := by
  intro u v
  obtain ⟨f, hf⟩ := m.realPeriods_surjective (Sum.elim u v)
  refine ⟨(realPartForm f).toSmooth, RealForm.isClosedForm_toSmooth (realPartForm_isClosedForm f),
    fun i => ⟨?_, ?_⟩⟩
  · rw [RealForm.chainPeriod_toSmooth, chainPeriod_realPartForm]
    exact congrFun hf (Sum.inl i)
  · rw [RealForm.chainPeriod_toSmooth, chainPeriod_realPartForm]
    exact congrFun hf (Sum.inr i)

/-- D4 for symplectic markings of rank `genus S`. -/
theorem deRhamPeriodsExistSmooth_of_genusEqMarkingCard [CompactSpace M] [T2Space M]
    {m : SymplecticMarking S κ} (h : GenusEqMarkingCard S m) : DeRhamPeriodsExistSmooth S m :=
  (m.toNondegChainMarking h).deRhamPeriodsExistSmooth

/-! ### L1, real half: the real potential of a form with imaginary loop periods -/

section RealSpan

variable [PreconnectedSpace M]

/-- The real part of `∫_C f` along the chosen chain from `p₀` to `p`. -/
def rePotential (f : holForms S) (p₀ p : M) : ℝ :=
  (chartChainIntegral S (exists_chartChain (S := S) p₀ p).choose_spec.choose f).re

theorem rePotential_eq (f : holForms S) (hf : ∀ γ : ChartLoop S, (chainIntegral S γ f).re = 0)
    (p₀ : M) {n : ℕ} (C : ChartChain S n) (hs : C.start = p₀) :
    rePotential f p₀ C.finish = (chartChainIntegral S C f).re := by
  obtain ⟨hs', hf'⟩ := (exists_chartChain (S := S) p₀ C.finish).choose_spec.choose_spec
  set C₀ := (exists_chartChain (S := S) p₀ C.finish).choose_spec.choose
  obtain ⟨k, L, hLs, hLf, hL⟩ := exists_chain_sub _ C C₀ hf'
  have hloop := hf ⟨k, L, hLf.trans (hs.trans (hs'.symm.trans hLs.symm))⟩
  rw [chainIntegral_apply] at hloop
  change (L.integral (holFormToDifferential S f)).re = 0 at hloop
  rw [hL, Complex.sub_re] at hloop
  change (C₀.integral (holFormToDifferential S f)).re = (C.integral (holFormToDifferential S f)).re
  linarith

/-- Local primitive data in the chart `i` at `q`. -/
theorem exists_local_primitive (f : holForms S) (i : S.ι) {q : M} (hq : q ∈ (S.chart i).source) :
    ∃ r > 0, ∃ F : ℂ → ℂ, ball (S.chart i q) r ⊆ (S.chart i).target ∧
      ∀ z ∈ ball (S.chart i q) r, HasDerivAt F (f.1 i z) z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target _ ((S.chart i).map_source hq)
  obtain ⟨F, hF⟩ := ((f.2.1 i).mono hball).isExactOn_ball
  exact ⟨r, hr, F, hball, hF⟩

/-- On a chart disc, the potential is a constant plus `Re` of a holomorphic primitive. -/
theorem rePotential_local (f : holForms S) (hf : ∀ γ : ChartLoop S, (chainIntegral S γ f).re = 0)
    (p₀ : M) (i : S.ι) {q : M} (hq : q ∈ (S.chart i).source) {r : ℝ}
    (hball : ball (S.chart i q) r ⊆ (S.chart i).target) {F : ℂ → ℂ}
    (hF : ∀ z ∈ ball (S.chart i q) r, HasDerivAt F (f.1 i z) z) {z' : ℂ}
    (hz' : z' ∈ ball (S.chart i q) r) :
    rePotential f p₀ ((S.chart i).symm z') = rePotential f p₀ q + (F z' - F (S.chart i q)).re := by
  obtain ⟨n, C, hs, hfin⟩ := exists_chartChain (S := S) p₀ q
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz'
  have hc : S.chart i q ∈ ball (S.chart i q) r := mem_ball_self hr
  have hmem := segCurve_mem_ball hc hz'
  have hjoin : C.finish = (S.chart i).symm (segCurve (S.chart i q) z' 0) := by
    simp [segCurve, hfin, (S.chart i).left_inv hq]
  set C' := C.appendSegment i (segCurve (S.chart i q) z') (contDiff_segCurve _ _)
    (hmem.mono_right hball) hjoin
  have hC'fin : C'.finish = (S.chart i).symm z' := by simp [C', segCurve]
  have hC's : C'.start = p₀ := by simp [C', hs]
  have hq' : rePotential f p₀ q = (chartChainIntegral S C f).re :=
    hfin ▸ rePotential_eq f hf p₀ C hs
  rw [← hC'fin, rePotential_eq f hf p₀ C' hC's, hq']
  change (C'.integral (holFormToDifferential S f)).re =
    (C.integral (holFormToDifferential S f)).re + _
  simp only [C', ChartChain.appendSegment_integral]
  have hseg := integral_segCurve_primitive (E := ℂ) (g := fun z => f.1 i z) (G := F) hF
    ((f.2.1 i).continuousOn.mono hball) hc hz'
  rw [period]
  simp only [coefficient_holFormToDifferential]
  rw [hseg, Complex.add_re]

theorem rePotential_continuous (f : holForms S)
    (hf : ∀ γ : ChartLoop S, (chainIntegral S γ f).re = 0) (p₀ : M) :
    Continuous (rePotential f p₀) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨i, hq⟩ := S.cover q
  obtain ⟨r, hr, F, hball, hF⟩ := exists_local_primitive f i hq
  have hev : rePotential f p₀ =ᶠ[𝓝 q]
      fun x => rePotential f p₀ q + (F (S.chart i x) - F (S.chart i q)).re := by
    have h1 : (S.chart i) ⁻¹' ball (S.chart i q) r ∈ 𝓝 q :=
      (S.chart i).continuousAt hq (isOpen_ball.mem_nhds (mem_ball_self hr))
    filter_upwards [h1, (S.chart i).open_source.mem_nhds hq] with x hx hxs
    rw [← rePotential_local f hf p₀ i hq hball hF hx, (S.chart i).left_inv hxs]
  refine ContinuousAt.congr ?_ hev.symm
  have hFc : ContinuousAt F (S.chart i q) := (hF _ (mem_ball_self hr)).continuousAt
  exact continuousAt_const.add (Complex.continuous_re.continuousAt.comp
    ((hFc.comp ((S.chart i).continuousAt hq)).sub continuousAt_const))

/-- `Re F` constant near `c` when it has a local maximum at `c` (via `|exp F|`). -/
theorem re_eventually_eq_of_isLocalMax {F : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ z ∈ ball c r, DifferentiableAt ℂ F z) (hmax : ∀ z ∈ ball c r, (F z).re ≤ (F c).re) :
    ∀ᶠ z in 𝓝 c, cexp (F z) = cexp (F c) := by
  have hd : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ (fun z => cexp (F z)) z :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun z hz =>
      (hF z hz).cexp
  refine Complex.eventually_eq_of_isLocalMax_norm hd ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
  simp only [Function.comp, Complex.norm_exp]
  exact Real.exp_le_exp.2 (hmax z hz)

/-- **The potential is constant** on a compact connected surface (maximum principle). -/
theorem rePotential_const [CompactSpace M] [Nonempty M] (f : holForms S)
    (hf : ∀ γ : ChartLoop S, (chainIntegral S γ f).re = 0) (p₀ : M) :
    ∃ c, ∀ p, rePotential f p₀ p = c := by
  have hcont := rePotential_continuous f hf p₀
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  refine ⟨rePotential f p₀ q, fun p => ?_⟩
  set Z := {p | rePotential f p₀ p = rePotential f p₀ q}
  have hZc : IsClosed Z := isClosed_eq hcont continuous_const
  have hZo : IsOpen Z := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨i, hxi⟩ := S.cover x
    obtain ⟨r, hr, F, hball, hF⟩ := exists_local_primitive f i hxi
    have hmax : ∀ z ∈ ball (S.chart i x) r, (F z).re ≤ (F (S.chart i x)).re := by
      intro z hz
      have h1 := rePotential_local f hf p₀ i hxi hball hF hz
      have h2 : rePotential f p₀ ((S.chart i).symm z) ≤ rePotential f p₀ x := by
        rw [hx]; exact hq (mem_univ _)
      rw [Complex.sub_re] at h1
      linarith
    have hev := re_eventually_eq_of_isLocalMax hr
      (fun z hz => (hF z hz).differentiableAt) hmax
    have hev' : ∀ᶠ z in 𝓝 (S.chart i x), z ∈ ball (S.chart i x) r ∧
        cexp (F z) = cexp (F (S.chart i x)) :=
      (isOpen_ball.eventually_mem (mem_ball_self hr)).and hev
    have h1 : (S.chart i) ⁻¹' {z | z ∈ ball (S.chart i x) r ∧
        cexp (F z) = cexp (F (S.chart i x))} ∈ 𝓝 x := (S.chart i).continuousAt hxi hev'
    filter_upwards [h1, (S.chart i).open_source.mem_nhds hxi] with y hy hys
    obtain ⟨hyb, hye⟩ := hy
    have hre : (F (S.chart i y)).re = (F (S.chart i x)).re := by
      have := congrArg (fun w => Real.log ‖w‖) hye
      simpa only [Complex.norm_exp, Real.log_exp] using this
    have h3 := rePotential_local f hf p₀ i hxi hball hF hyb
    rw [(S.chart i).left_inv hys, Complex.sub_re, hre, sub_self, add_zero] at h3
    change rePotential f p₀ y = rePotential f p₀ q
    rw [h3]
    exact hx
  have hZ : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨q, rfl⟩
  have : p ∈ Z := hZ ▸ mem_univ p
  exact this

/-- **A holomorphic form whose loop periods are all imaginary is zero** (compact connected
surface). This is the real half of L1. -/
theorem eq_zero_of_re_loopPeriods [CompactSpace M] [Nonempty M] (f : holForms S)
    (hf : ∀ γ : ChartLoop S, (chainIntegral S γ f).re = 0) : f = 0 := by
  obtain ⟨p₀⟩ := ‹Nonempty M›
  obtain ⟨c, hc⟩ := rePotential_const f hf p₀
  apply Subtype.ext
  funext i z
  change f.1 i z = 0
  by_cases hz : z ∈ (S.chart i).target
  · have hq : (S.chart i).symm z ∈ (S.chart i).source := (S.chart i).map_target hz
    have hcz : S.chart i ((S.chart i).symm z) = z := (S.chart i).right_inv hz
    obtain ⟨r, hr, F, hball, hF⟩ := exists_local_primitive f i hq
    rw [hcz] at hball hF
    have hconst : ∀ w ∈ ball z r, (F w).re = (F z).re := by
      intro w hw
      have h1 := rePotential_local f hf p₀ i hq (by rwa [hcz]) (by rwa [hcz]) (by rwa [hcz])
        (z' := w)
      rw [hc, hc, hcz, Complex.sub_re] at h1
      linarith
    have hev := re_eventually_eq_of_isLocalMax hr (fun w hw => (hF w hw).differentiableAt)
      (fun w hw => (hconst w hw).le)
    have hderiv : HasDerivAt (fun w => cexp (F w)) (cexp (F z) * f.1 i z) z :=
      (hF z (mem_ball_self hr)).cexp
    have h0 : deriv (fun w => cexp (F w)) z = 0 := by
      rw [(show (fun w => cexp (F w)) =ᶠ[𝓝 z] fun _ => cexp (F z) from hev).deriv_eq]
      exact deriv_const _ _
    rw [hderiv.deriv] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Complex.exp_ne_zero _)
  · exact f.2.2.1 i z hz

end RealSpan

/-! ### L1 from discreteness -/

section Lattice

variable [CompactSpace M] [T2Space M]

variable (S) in
/-- **Discreteness of the loop periods** (the remaining input of L1): a loop period that is
uniformly small on the standard basis of `holForms S` is zero. -/
def LoopPeriodsDiscrete : Prop :=
  letI := holForms_finiteDimensional (S := S)
  ∃ ε > 0, ∀ φ ∈ loopPeriods S,
    (∀ j, ‖φ (Module.finBasis ℂ (holForms S) j)‖ < ε) → φ = 0

/-- A real functional on `ℂⁿ` is `x ↦ Re (Σ cⱼ xⱼ)`. -/
theorem realFunctional_eq {n : ℕ} (ℓ : (Fin n → ℂ) →ₗ[ℝ] ℝ) (x : Fin n → ℂ) :
    ℓ x = (∑ j, (((ℓ (Pi.single j 1) : ℝ) : ℂ) - I * ((ℓ (Pi.single j I) : ℝ) : ℂ)) * x j).re := by
  have hx : x = ∑ j, ((x j).re • (Pi.single j (1 : ℂ) : Fin n → ℂ) +
      (x j).im • (Pi.single j I : Fin n → ℂ)) := by
    funext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp only [if_true, Complex.real_smul, mul_one]
    exact (Complex.re_add_im _).symm
  conv_lhs => rw [hx]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_re, sub_re, ofReal_re, mul_im, I_re, I_im, ofReal_im, sub_im]
  ring

variable [PreconnectedSpace M] [Nonempty M]

/-- **L1 from discreteness**: a discrete loop-period group is free of rank `2 · genus S`. -/
theorem loopLatticeRank_of_discrete (hD : LoopPeriodsDiscrete S) : LoopLatticeRank S := by
  haveI := holForms_finiteDimensional (S := S)
  set n := Module.finrank ℂ (holForms S)
  set b := Module.finBasis ℂ (holForms S)
  obtain ⟨ε, hε, hdisc⟩ := hD
  let evH : (holForms S →ₗ[ℂ] ℂ) →+ (Fin n → ℂ) :=
    { toFun := fun φ j => φ (b j), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hinj : Function.Injective evH := by
    intro φ ψ h
    exact b.ext fun j => congrFun h j
  let L : Submodule ℤ (Fin n → ℂ) := (loopPeriods S).toIntSubmodule.map evH.toIntLinearMap
  have hmemL : ∀ φ ∈ loopPeriods S, evH φ ∈ L := fun φ hφ => Submodule.mem_map_of_mem hφ
  haveI hLd : DiscreteTopology L := by
    refine discreteTopology_iff_isOpen_singleton_zero.mpr ⟨ball 0 ε, isOpen_ball, ?_⟩
    ext ⟨x, hx⟩
    simp only [mem_preimage, mem_ball_zero_iff, mem_singleton_iff]
    constructor
    · intro hxε
      obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.1 hx
      have h0 : φ = 0 := hdisc φ hφ fun j => lt_of_le_of_lt (norm_le_pi_norm (evH φ) j) hxε
      apply Subtype.ext
      change evH φ = 0
      rw [h0, map_zero]
    · intro h
      have hx0 : x = 0 := congrArg Subtype.val h
      rw [hx0]
      simpa using hε
  haveI hLz : IsZLattice ℝ L := by
    refine ⟨?_⟩
    by_contra hne
    obtain ⟨ℓ, hℓ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set c : Fin n → ℂ := fun j => ((ℓ (Pi.single j 1) : ℝ) : ℂ) - I * ((ℓ (Pi.single j I) : ℝ) : ℂ)
    set f : holForms S := ∑ j, c j • b j
    have hf : ∀ γ : ChartLoop S, (chainIntegral S γ f).re = 0 := by
      intro γ
      have hγ : evH (chainIntegral S γ) ∈ Submodule.span ℝ (L : Set (Fin n → ℂ)) :=
        Submodule.subset_span (hmemL _ (chainIntegral_mem_loopPeriods γ))
      have h0 := hker hγ
      rw [LinearMap.mem_ker, realFunctional_eq] at h0
      rw [← h0, map_sum]
      simp only [map_smul, smul_eq_mul]
      rfl
    have hf0 := eq_zero_of_re_loopPeriods f hf
    have hc : ∀ j, c j = 0 := by
      have := (Fintype.linearIndependent_iff.1 b.linearIndependent) c hf0
      exact this
    apply hℓ
    refine LinearMap.ext fun x => ?_
    rw [realFunctional_eq]
    simp only [LinearMap.zero_apply]
    change (∑ j, c j * x j).re = 0
    simp [hc]
  -- the rank
  have hrank : Module.finrank ℤ L = 2 * genus S := by
    rw [ZLattice.rank ℝ L, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Complex.finrank_real_complex, smul_eq_mul, genus]
    ring
  haveI := ZLattice.module_finite ℝ L
  haveI := ZLattice.module_free ℝ L
  let bL := Module.finBasisOfFinrankEq ℤ L hrank
  let e₀ : loopPeriods S →+ L :=
    { toFun := fun φ => ⟨evH (φ : holForms S →ₗ[ℂ] ℂ), hmemL _ φ.2⟩
      map_zero' := Subtype.ext (map_zero evH)
      map_add' := fun φ ψ => Subtype.ext (map_add evH (φ : holForms S →ₗ[ℂ] ℂ) ψ) }
  have he : Function.Bijective e₀ := by
    refine ⟨fun φ ψ h => Subtype.ext (hinj (congrArg Subtype.val h)), fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.1 hx
    exact ⟨⟨φ, hφ⟩, rfl⟩
  exact ⟨bL.map (AddEquiv.ofBijective e₀ he).toIntLinearEquiv.symm⟩

end Lattice

end ArithCoh.Theta
