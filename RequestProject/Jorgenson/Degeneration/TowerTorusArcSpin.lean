module

public import RequestProject.Jorgenson.Degeneration.TowerTorusArcGeom

/-!
# Spin evenness of the neck closures of the translated crossing arc

Codex's plumbed spin structure `QF M hcharts τ` of `torusSpinR … true true` at the marked pair
`M`, for a real positive parameter `τ = s`. For the line cocycle `c = spinCocycle (QF …)`:

* inside the flat chart `iQ`: `c = 1`;
* at the junction `E = p₁ + ε/2` (flat chart → neck): `c = 4` (`coeffQ_E`, given that the spin
  change of `torusSpinR` from `iQ` to the first marked chart at `E` is `√ε = 1/4`);
* at the seam `z = 2s` (neck → flat chart): `c = i/(8√s)` (`coeffQ_S`, given the spin change
  `1/4` from `iQ` to the second marked chart at `S = p₂ + ε/2`; `neckSpinRoot τ = −i√s`).

A neck closure `bNew` of the arc (`Closes`) is the arc followed by `neckCrossing τ (1/2) ∘ φ` for
**any** C¹ reparametrization `φ` with `φ 0 = 0`, `φ 1 = 1`: by regularity of `bNew` the velocity
`φ' · (neckCrossing · log)` never vanishes, so `φ' > 0` on `[0, 1]` (mean value theorem and
intermediate values), and the neck velocity is real negative. The sign chase of pair 0 then
forbids a periodic square-root lift: **`closes_spinQuadratic : q(bNew) = 0`**, independent of
`φ`; hence `arcSpinEvenQ : ArcSpinEven … (arcGeomQ M hb1)`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open scoped ComplexOrder
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.Degeneration.TowerTorusBase ArithCoh.Jorgenson.Degeneration.TowerFay2
open ArithCoh.Jorgenson.ThetaBridge

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerTorusArc

open ArithCoh.Jorgenson.Degeneration.PairZero (arcCurve g1 hseg g3 x1 y1 x2 y2 x3 y3 x1' y1'
  x2' x3' y3' mkC)

/-! ### A generic coefficient -/

theorem coeff_same' {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {S : FiniteHolAtlas X} (P : SpinAtlas S)
    (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) : (spinCocycle P).coeff i i z = 1 := by
  have hmem : z ∈ (transition S.chart i i).source := ⟨hz, (S.chart i).map_target hz⟩
  change spinLineCoeff P i i z = 1
  rw [spinLineCoeff_of_mem _ _ _ hmem]
  exact P.self _ _ ((S.chart i).map_target hz)

variable {b : ℝ} {hb : 0 < b} {d : ℕ} (M : PairSpec b hb d)

theorem hr₁Q : (torusAtlasR b hb d).chart M.e₁ = M.B.first := M.first_eq.symm
theorem hr₂Q : (torusAtlasR b hb d).chart M.e₂ = M.B.second := M.second_eq.symm

/-! ### Marked-chart sources -/

theorem first_source {W : ℂ} (hW : ‖W - M.p₁‖ ≤ eps b) : proj b hb W ∈ M.B.first.source := by
  have hep := eps_pos b hb
  set u : ℂ := (W - M.p₁) / eps b with hu
  have hun : ‖u‖ ≤ 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hep, div_le_one hep]
    exact hW
  have ht : u ∈ M.B.first.target := M.B.first_disk (by simpa using hun)
  have hs : M.B.first.symm u = proj b hb W := by
    have hne := eps_ne_zero b hb
    rw [M.first_symm, hu]; congr 1; field_simp; ring
  rw [← hs]; exact M.B.first.map_target ht

theorem second_source {W : ℂ} (hW : ‖W - M.p₂‖ ≤ eps b) : proj b hb W ∈ M.B.second.source := by
  have hep := eps_pos b hb
  set u : ℂ := (W - M.p₂) / eps b with hu
  have hun : ‖u‖ ≤ 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hep, div_le_one hep]
    exact hW
  have ht : u ∈ M.B.second.target := M.B.second_disk (by simpa using hun)
  have hs : M.B.second.symm u = proj b hb W := by
    have hne := eps_ne_zero b hb
    rw [M.second_symm, hu]; congr 1; field_simp; ring
  rw [← hs]; exact M.B.second.map_target ht

variable (hb1 : 1 ≤ b) [ChartedSpace ℂ FlatTorus]
variable (hcharts : ∀ i, (torusAtlasR b hb d).chart i ∈ complexGroupoid.maximalAtlas FlatTorus)

/-! ### The fibre atlas and its spin structure -/

/-- The plumbing fibre atlas at the marked pair `M`. -/
abbrev FibQ (τ : Parameter) : FiniteHolAtlas (Fiber M.B τ) :=
  pairFib hcharts (hr₁Q M) (hr₂Q M) τ

/-- Codex's plumbed spin structure of `torusSpinR … true true` at `M`. -/
abbrev QF (τ : Parameter) : SpinAtlas (FibQ M hcharts τ) :=
  plumbingSpinAtlas M.B τ (torusAtlasR b hb d) (torusSpinR b hb d true true) M.e₁ M.e₂
    (hr₁Q M) (hr₂Q M) hcharts

section Charts

variable (τ : Parameter)

theorem FibQ_inl_symm (i : IdxR d) (w : ℂ) :
    ((FibQ M hcharts τ).chart (Sum.inl i)).symm w =
      exteriorInclusion M.B τ (((extAtlasQ M).chart i).symm w) := rfl

theorem FibQ_inl_apply (i : IdxR d) (x : M.B.exterior) :
    (FibQ M hcharts τ).chart (Sum.inl i) (exteriorInclusion M.B τ x) =
      (torusAtlasR b hb d).chart i x := by
  simp only [plumbingDifferentialAtlas, gluedAtlas, liftedChart, openAtlas,
    restrictionChart]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem FibQ_inr_apply (z : τ.neck) :
    (FibQ M hcharts τ).chart (Sum.inr ()) (neckInclusion M.B τ z) = z := by
  simp only [plumbingDifferentialAtlas, gluedAtlas, liftedChart]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem FibQ_inr_symm {z : ℂ} (hz : z ∈ τ.neck) :
    ((FibQ M hcharts τ).chart (Sum.inr ())).symm z = neckInclusion M.B τ ⟨z, hz⟩ :=
  neck_differential_chart_symm M.B τ (torusAtlasR b hb d) hcharts _ _ hz

theorem FibQ_inr_target {z : ℂ} (hz : z ∈ τ.neck) :
    z ∈ ((FibQ M hcharts τ).chart (Sum.inr ())).target := by
  change z ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
  rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  exact hz

theorem FibQ_target_eq (i : IdxR d) :
    ((FibQ M hcharts τ).chart (Sum.inl i)).target = ((extAtlasQ M).chart i).target := rfl

theorem QF_change_neck (i : IdxR d) (x : M.B.exterior) (hx : x ∈ (overlap M.B τ).source) :
    (QF M hcharts τ).change (Sum.inl i) (Sum.inr ()) (exteriorInclusion M.B τ x) =
      spinClutching M.B τ (torusAtlasR b hb d) (torusSpinR b hb d true true) M.e₁ M.e₂ i x :=
  plumbingSpinChange_neck M.B τ (torusAtlasR b hb d) (torusSpinR b hb d true true) M.e₁ M.e₂
    (hr₁Q M) (hr₂Q M) i x hx

end Charts

/-! ### The junction and seam coefficients -/

section Coeff

variable (τ : Parameter)
include hb1

/-- **The junction coefficient at `E = p₁ + ε/2`** (flat chart → neck) is `4`. -/
theorem coeffQ_E
    (hQ₁ : (torusSpinR b hb d true true).change (iQ M) M.e₁ (proj b hb (arcQ M 2 1)) = 1 / 4) :
    (spinCocycle (QF M hcharts τ)).coeff (Sum.inl (iQ M)) (Sum.inr ()) (arcQ M 2 1) = 4 := by
  set E : ℂ := arcQ M 2 1 with hE
  have he := eps_of_one_le hb1
  have hEt : E ∈ ((extAtlasQ M).chart (iQ M)).target := arcQ_mem M hb1 2 (by simp)
  set x := ((extAtlasQ M).chart (iQ M)).symm E with hxdef
  have hxv : (x : FlatTorus) = proj b hb E := extAtlasQ_symm_iQ M hEt
  have hEn : ‖E - M.p₁‖ ≤ eps b := by
    rw [hE, arcQ_two_one M hb1, he]; simp; norm_num [abs_of_pos]
  have hsrc : (x : FlatTorus) ∈ M.B.first.source := by rw [hxv]; exact first_source M hEn
  have hBx : M.B.first x = ((1 / 2 : ℝ) : ℂ) := by
    change M.B.first (x : FlatTorus) = _
    rw [hxv, first_proj M hEn, hE, arcQ_two_one M hb1, he]; push_cast; ring
  have hfs : x ∈ (firstBranch M.B τ).source :=
    firstBranch_mem_source M.B τ x hsrc (by rw [hBx]; simp; norm_num)
  have hov : x ∈ (overlap M.B τ).source := by rw [overlap_source]; exact Or.inl hfs
  have hp : ((FibQ M hcharts τ).chart (Sum.inl (iQ M))).symm E = exteriorInclusion M.B τ x := rfl
  have hpW : exteriorInclusion M.B τ x ∈ ((FibQ M hcharts τ).chart (Sum.inl (iQ M))).source := by
    rw [← hp]; exact ((FibQ M hcharts τ).chart (Sum.inl (iQ M))).map_target hEt
  have hpn : exteriorInclusion M.B τ x ∈ ((FibQ M hcharts τ).chart (Sum.inr ())).source := by
    rw [glue_first M.B τ x hfs]
    have := ((FibQ M hcharts τ).chart (Sum.inr ())).map_target
      (FibQ_inr_target M hcharts τ (firstBranch M.B τ x).2)
    rwa [FibQ_inr_symm M hcharts τ (firstBranch M.B τ x).2] at this
  have hmem : E ∈ (transition (FibQ M hcharts τ).chart (Sum.inl (iQ M)) (Sum.inr ())).source := by
    refine ⟨hEt, ?_⟩
    simp only [Set.mem_preimage, OpenPartialHomeomorph.symm_symm]
    rw [hp]; exact hpn
  change spinLineCoeff (QF M hcharts τ) (Sum.inl (iQ M)) (Sum.inr ()) E = 4
  rw [spinLineCoeff_of_mem _ _ _ hmem, hp]
  have hcomp := (QF M hcharts τ).comp (Sum.inr ()) (Sum.inl (iQ M)) (Sum.inr ())
    (exteriorInclusion M.B τ x) ⟨⟨hpn, hpW⟩, hpn⟩
  rw [(QF M hcharts τ).self _ _ hpn, QF_change_neck M hcharts τ (iQ M) x hov,
    spinClutching_first M.B τ (torusAtlasR b hb d) (torusSpinR b hb d true true) M.e₁ M.e₂ _ x
      hfs, hxv, hQ₁] at hcomp
  have : (1 / 4 : ℂ) ≠ 0 := by norm_num
  field_simp at hcomp
  linear_combination hcomp

/-- **The seam coefficient at `z = 2s`** (neck → flat chart) is `i/(8√s)`. -/
theorem coeffQ_S {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
    (hQ₂ : (torusSpinR b hb d true true).change (iQ M) M.e₂ (proj b hb (arcQ M 0 0)) = 1 / 4) :
    (spinCocycle (QF M hcharts τ)).coeff (Sum.inr ()) (Sum.inl (iQ M)) ((2 * s : ℝ) : ℂ) =
      I * ((1 / (8 * Real.sqrt s) : ℝ) : ℂ) := by
  have hsl : s < 1 / 16 := PairZero.s_lt_sixteenth τ hs
  have he := eps_of_one_le hb1
  set z : ℂ := ((2 * s : ℝ) : ℂ) with hz
  have hzn : ‖z‖ = 2 * s := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hneck : z ∈ τ.neck := by
    change ‖τ.value‖ < ‖z‖ ∧ ‖z‖ < 1
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hzn]
    constructor <;> linarith
  set S0 : ℂ := arcQ M 0 0 with hS0
  have hSt : S0 ∈ ((extAtlasQ M).chart (iQ M)).target := arcQ_mem M hb1 0 (by simp)
  set x := ((extAtlasQ M).chart (iQ M)).symm S0 with hxdef
  have hxv : (x : FlatTorus) = proj b hb S0 := extAtlasQ_symm_iQ M hSt
  have hSn : ‖S0 - M.p₂‖ ≤ eps b := by
    rw [hS0, arcQ_zero_zero M hb1, he]; simp; norm_num [abs_of_pos]
  have hsrc0 : (x : FlatTorus) ∈ M.B.second.source := by rw [hxv]; exact second_source M hSn
  have hBx : M.B.second x = ((1 / 2 : ℝ) : ℂ) := by
    change M.B.second (x : FlatTorus) = _
    rw [hxv, second_proj M hSn, hS0, arcQ_zero_zero M hb1, he]; push_cast; ring
  have hss : x ∈ (secondBranch M.B τ).source :=
    secondBranch_mem_source M.B τ x hsrc0 (by rw [hBx]; simp; norm_num)
  have hov : x ∈ (overlap M.B τ).source := by rw [overlap_source]; exact Or.inr hss
  have hsb : secondBranch M.B τ x = ⟨z, hneck⟩ := by
    apply Subtype.ext
    rw [secondBranch_apply _ _ _ hss]
    change τ.value / M.B.second x = z
    rw [hBx, hs, hz]
    push_cast; ring
  have hp : ((FibQ M hcharts τ).chart (Sum.inr ())).symm z = exteriorInclusion M.B τ x := by
    rw [FibQ_inr_symm M hcharts τ hneck, ← hsb, ← glue_second M.B τ x hss]
  have htgt : z ∈ ((FibQ M hcharts τ).chart (Sum.inr ())).target :=
    FibQ_inr_target M hcharts τ hneck
  have hpW : exteriorInclusion M.B τ x ∈ ((FibQ M hcharts τ).chart (Sum.inl (iQ M))).source := by
    have : ((FibQ M hcharts τ).chart (Sum.inl (iQ M))).symm S0 = exteriorInclusion M.B τ x := rfl
    rw [← this]; exact ((FibQ M hcharts τ).chart (Sum.inl (iQ M))).map_target hSt
  have hmem : z ∈ (transition (FibQ M hcharts τ).chart (Sum.inr ()) (Sum.inl (iQ M))).source := by
    refine ⟨htgt, ?_⟩
    simp only [Set.mem_preimage, OpenPartialHomeomorph.symm_symm]
    rw [hp]; exact hpW
  change spinLineCoeff (QF M hcharts τ) (Sum.inr ()) (Sum.inl (iQ M)) z = _
  rw [spinLineCoeff_of_mem _ _ _ hmem, hp, QF_change_neck M hcharts τ (iQ M) x hov,
    spinClutching_second M.B τ (torusAtlasR b hb d) (torusSpinR b hb d true true) M.e₁ M.e₂ _ x
      hss, hBx, hxv, hQ₂, PairZero.neckSpinRoot_real τ hs hs0]
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hsqC : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

end Coeff


/-! ### The neck velocity of any closure -/

/-- A C¹ reparametrization `φ` of `[0, 1]` (`φ 0 = 0`, `φ 1 = 1`) with nonvanishing derivative
on `[0, 1]` has positive derivative there. -/
theorem deriv_pos_of_ne {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) (hφ : ContDiff ℝ 1 φ)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, deriv φ t ≠ 0) : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t := by
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope φ zero_lt_one hφ.continuous.continuousOn
    ((hφ.differentiable one_ne_zero).differentiableOn)
  rw [hφ0, hφ1] at hcd
  norm_num at hcd
  intro t ht
  by_contra hneg
  push_neg at hneg
  have hlt : deriv φ t < 0 := lt_of_le_of_ne hneg (hne t ht)
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hsub : uIcc t c ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht hcI
  have hcont : ContinuousOn (deriv φ) (uIcc t c) := (hφ.continuous_deriv le_rfl).continuousOn
  have h0 : (0 : ℝ) ∈ uIcc (deriv φ t) (deriv φ c) := by
    rw [hcd]; exact ⟨by simp [hlt.le], by simp⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hcont h0
  exact hne y (hsub hy) hy0

section Lift

variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)

include hs hs0 in
/-- The velocity of `neckCrossing τ (1/2) ∘ φ` is real. -/
theorem neck_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    deriv (fun t => neckCrossing τ (1 / 2) (φ t)) t =
      ((deriv φ t * (1 / 2 * Real.exp (PairZero.nL s (1 / 2) * φ t) * PairZero.nL s (1 / 2)) :
        ℝ) : ℂ) := by
  have hφd : HasDerivAt φ (deriv φ t) t := ((hφ.differentiable one_ne_zero) t).hasDerivAt
  have h := (neckCrossing_hasDerivAt τ (1 / 2) (φ t)).scomp t hφd
  rw [show (fun t => neckCrossing τ (1 / 2) (φ t)) = neckCrossing τ (1 / 2) ∘ φ from rfl,
    h.deriv, PairZero.neckCrossing_real τ hs hs0 (1 / 2) PairZero.hr_half,
    PairZero.crossingLog_real τ hs hs0 (1 / 2) PairZero.hr_half]
  push_cast
  rw [Complex.real_smul]

include hs hs0 in
theorem neck_deriv_neg {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) (hφ : ContDiff ℝ 1 φ)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t => neckCrossing τ (1 / 2) (φ t)) t ≠ 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ e : ℝ, e < 0 ∧
      deriv (fun t => neckCrossing τ (1 / 2) (φ t)) t = (e : ℂ) := by
  have hL := PairZero.nL_half_neg τ hs hs0
  have hpos := deriv_pos_of_ne hφ0 hφ1 hφ (fun t ht h0 => hreg t ht (by
    rw [neck_deriv τ hs hs0 hφ, h0]; simp))
  intro t ht
  refine ⟨_, ?_, neck_deriv τ hs hs0 hφ t⟩
  have : 0 < deriv φ t * (1 / 2 * Real.exp (PairZero.nL s (1 / 2) * φ t)) :=
    mul_pos (hpos t ht) (by positivity)
  nlinarith

end Lift

/-! ### No periodic lift along a neck closure -/

/-- The sign chase around the loop. -/
theorem sign_chase {A a b' d' e : ℝ} (he : 0 < e) (h0 : 0 < A * -a) (h1 : 0 < a * b')
    (h2 : 0 < b' * (4 * d')) (h3 : 0 < d' * (e * A)) : False := by
  rcases lt_trichotomy A 0 with hA | hA | hA
  · have ha : 0 < a := by nlinarith
    have hb' : 0 < b' := by nlinarith
    have hd : 0 < d' := by nlinarith
    have : e * A < 0 := by nlinarith
    nlinarith
  · rw [hA] at h0; simp at h0
  · have ha : a < 0 := by nlinarith
    have hb' : b' < 0 := by nlinarith
    have hd : d' < 0 := by nlinarith
    have : 0 < e * A := by nlinarith
    nlinarith

section Closure

variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
include hb1 hs hs0

/-- **No square-root lift along a neck closure of the arc is periodic**, whatever the
reparametrization of the neck crossing. -/
theorem closes_not_periodic
    (hQ₁ : (torusSpinR b hb d true true).change (iQ M) M.e₁ (proj b hb (arcQ M 2 1)) = 1 / 4)
    (hQ₂ : (torusSpinR b hb d true true).change (iQ M) M.e₂ (proj b hb (arcQ M 0 0)) = 1 / 4)
    (bNew : ArithCoh.Theta.EmbeddedLoop (FibQ M hcharts τ))
    (hcl : Closes hcharts (hr₁Q M) (hr₂Q M) (arcGeomQ M hb1) τ bNew) :
    ¬ ArithCoh.Theta.SpinLiftPeriodic (FibQ M hcharts τ) (spinCocycle (QF M hcharts τ))
      (fun _ _ => 1) bNew.toImmersedLoop := by
  rcases bNew with ⟨⟨⟨len, chain, closed⟩, reg, vj, vs⟩, inj⟩
  obtain ⟨h, hk, hl, φ, hφ0, hφ1, hφ, -, hφc⟩ := hcl
  dsimp only at h hk hl hφc reg vj vs inj
  subst h
  rintro ⟨u, hcont, hpos, hjoin, hseam⟩
  have e0 : chain.index 0 = Sum.inl (iQ M) ∧ chain.curve 0 = arcQ M 0 := hk 0
  have e1 : chain.index 1 = Sum.inl (iQ M) ∧ chain.curve 1 = arcQ M 1 := hk 1
  have e2 : chain.index 2 = Sum.inl (iQ M) ∧ chain.curve 2 = arcQ M 2 := hk 2
  have e3i : chain.index 3 = Sum.inr () := hl
  have e3c : chain.curve 3 = fun t => neckCrossing τ (1 / 2) (φ t) := hφc
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the positivity conditions, segment by segment
  have p0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 * u 0 t ^ 2 * deriv g1 t := by
    intro t ht; have := hpos 0 t ht; rwa [e0.2, arcQ_deriv] at this
  have p1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 * u 1 t ^ 2 * deriv hseg t := by
    intro t ht; have := hpos 1 t ht; rwa [e1.2, arcQ_deriv] at this
  have p2 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 * u 2 t ^ 2 * deriv g3 t := by
    intro t ht; have := hpos 2 t ht; rwa [e2.2, arcQ_deriv] at this
  have p3 : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < 1 * u 3 t ^ 2 * deriv (fun t => neckCrossing τ (1 / 2) (φ t)) t := by
    intro t ht; have := hpos 3 t ht; rwa [e3c] at this
  have hneg := neck_deriv_neg τ hs hs0 hφ0 hφ1 hφ (fun t ht => by
    have := reg 3 t (by rwa [uIcc_of_le zero_le_one]); rwa [e3c] at this)
  -- the joins
  have j0 : u 0 1 = u 1 0 := by
    have h := hjoin (0 : Fin 3)
    change u 0 1 = (spinCocycle (QF M hcharts τ)).coeff (chain.index 0) (chain.index 1)
      (chain.curve 0 1) * u 1 0 at h
    rw [e0.1, e1.1, e0.2, coeff_same' (QF M hcharts τ) (Sum.inl (iQ M)) (arcQ_mem M hb1 0 h1),
      one_mul] at h
    exact h
  have j1 : u 1 1 = u 2 0 := by
    have h := hjoin (1 : Fin 3)
    change u 1 1 = (spinCocycle (QF M hcharts τ)).coeff (chain.index 1) (chain.index 2)
      (chain.curve 1 1) * u 2 0 at h
    rw [e1.1, e2.1, e1.2, coeff_same' (QF M hcharts τ) (Sum.inl (iQ M)) (arcQ_mem M hb1 1 h1),
      one_mul] at h
    exact h
  have j2 : u 2 1 = 4 * u 3 0 := by
    have h := hjoin (2 : Fin 3)
    change u 2 1 = (spinCocycle (QF M hcharts τ)).coeff (chain.index 2) (chain.index 3)
      (chain.curve 2 1) * u 3 0 at h
    rw [e2.1, e3i, e2.2, coeffQ_E M hb1 hcharts τ hQ₁] at h
    exact h
  have js : u 3 1 = I * ((1 / (8 * Real.sqrt s) : ℝ) : ℂ) * u 0 0 := by
    change u 3 1 = (spinCocycle (QF M hcharts τ)).coeff (chain.index 3) (chain.index 0)
      (chain.curve 3 1) * u 0 0 at hseam
    have hN : chain.curve 3 1 = ((2 * s : ℝ) : ℂ) := by
      rw [e3c]
      simp only [hφ1]
      rw [neckCrossing_one τ (1 / 2) (by norm_num), hs]
      push_cast; ring
    rw [e3i, e0.1, hN, coeffQ_S M hb1 hcharts τ hs hs0 hQ₂] at hseam
    exact hseam
  -- segment 0: `u₀ · ((1−t) + it)` is real of constant sign
  set q : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) + (t : ℂ) * I with hq
  have r0 : ∀ t ∈ Icc (0 : ℝ) 1, (u 0 t * q t).im = 0 ∧ (u 0 t * q t).re ≠ 0 := by
    intro t ht
    have h := p0 t ht
    rw [PairZero.g1_deriv, PairZero.g1_vel] at h
    have e : 1 * u 0 t ^ 2 * ((3 / 16 : ℂ) * q t ^ 2) = ((3 / 16 : ℝ) : ℂ) * (u 0 t * q t) ^ 2 := by
      push_cast; ring
    rw [e] at h
    exact PairZero.real_of_pos_sq (by norm_num) h
  have s0 := PairZero.pos_mul_of_ne_zero' (g := fun t => (u 0 t * q t).re)
    (by
      refine Complex.continuous_re.comp_continuousOn ((hcont 0).mul ?_)
      exact (Continuous.continuousOn (by simp only [hq]; fun_prop)))
    (fun t ht => (r0 t ht).2)
  simp only [hq] at s0
  have hq0 : ((1 - 0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 1 := by simp
  have hq1 : ((1 - 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I = I := by simp
  rw [hq0, hq1, mul_one] at s0
  have hA0 : (u 0 0).im = 0 := by
    have := (r0 0 h0).1; simp only [hq, hq0, mul_one] at this; exact this
  have s0' : 0 < (u 0 0).re * (-(u 0 1).im) := by
    have e : (u 0 1 * I).re = -(u 0 1).im := by simp
    rw [e] at s0; exact s0
  -- segment 1: purely imaginary
  have s1 := PairZero.pos_mul_of_ne_zero' (g := fun t => (u 1 t).im)
    (Complex.continuous_im.comp_continuousOn (hcont 1))
    (fun t ht => by
      have h := p1 t ht
      rw [PairZero.hseg_deriv] at h
      have hneg : x2' t < 0 := by obtain ⟨a, b⟩ := ht; unfold x2'; nlinarith
      exact (PairZero.re_im_of_pos' hneg h).2)
  -- segment 2: imaginary part of constant sign
  have s2 := PairZero.pos_mul_of_ne_zero' (g := fun t => (u 2 t).im)
    (Complex.continuous_im.comp_continuousOn (hcont 2))
    (fun t ht => by
      have h := p2 t ht
      rw [PairZero.g3_deriv] at h
      refine PairZero.im_ne_of_re_neg ?_ h
      have : x3' t < 0 := by unfold x3'; nlinarith [sq_nonneg (t - 1 / 2)]
      simpa using this)
  -- segment 3 (neck): purely imaginary
  have s3 := PairZero.pos_mul_of_ne_zero' (g := fun t => (u 3 t).im)
    (Complex.continuous_im.comp_continuousOn (hcont 3))
    (fun t ht => by
      have h := p3 t ht
      obtain ⟨e, he, hed⟩ := hneg t ht
      rw [hed] at h
      exact (PairZero.re_im_of_pos' he h).2)
  simp only at s1 s2 s3
  -- chase the signs
  rw [← j0] at s1
  rw [j1] at s1
  have hj2 : (u 2 1).im = 4 * (u 3 0).im := by rw [j2]; simp
  have hjs : (u 3 1).im = 1 / (8 * Real.sqrt s) * (u 0 0).re := by
    rw [js]; simp [hA0]
  rw [hj2] at s2
  rw [hjs] at s3
  have he : 0 < 1 / (8 * Real.sqrt s) := by have := Real.sqrt_pos.mpr hs0; positivity
  exact sign_chase he s0' s1 s2 s3

/-- **The spin quadratic form vanishes on every neck closure of the arc.** -/
theorem closes_spinQuadratic
    (hQ₁ : (torusSpinR b hb d true true).change (iQ M) M.e₁ (proj b hb (arcQ M 2 1)) = 1 / 4)
    (hQ₂ : (torusSpinR b hb d true true).change (iQ M) M.e₂ (proj b hb (arcQ M 0 0)) = 1 / 4)
    (bNew : ArithCoh.Theta.EmbeddedLoop (FibQ M hcharts τ))
    (hcl : Closes hcharts (hr₁Q M) (hr₂Q M) (arcGeomQ M hb1) τ bNew) :
    ArithCoh.Theta.spinQuadratic (FibQ M hcharts τ) (spinCocycle (QF M hcharts τ))
      (spinData_spinCocycle (QF M hcharts τ)) bNew.toImmersedLoop = 0 := by
  rw [spinQuadratic_spinCocycle_eq_one]
  classical
  unfold ArithCoh.Theta.spinQuadraticOf
  rw [if_neg (closes_not_periodic M hb1 hcharts τ hs hs0 hQ₁ hQ₂ bNew hcl)]

end Closure

include hb1 in
/-- **Spin evenness of the translated crossing arc** (all neck closures, all reparametrizations,
all parameters `τ = parameterValue k`), given the two marked spin changes `1/4`. -/
theorem arcSpinEvenQ
    (hQ₁ : (torusSpinR b hb d true true).change (iQ M) M.e₁ (proj b hb (arcQ M 2 1)) = 1 / 4)
    (hQ₂ : (torusSpinR b hb d true true).change (iQ M) M.e₂ (proj b hb (arcQ M 0 0)) = 1 / 4) :
    ArcSpinEven hcharts (hr₁Q M) (hr₂Q M) (torusSpinR b hb d true true) (arcGeomQ M hb1) := by
  refine Filter.Eventually.of_forall fun k τ hτ bNew hcl => ?_
  have hs : τ.value = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by
    rw [hτ, ArithCoh.Jorgenson.Degeneration.Fay.parameterValue]; push_cast; rfl
  exact closes_spinQuadratic M hb1 hcharts τ hs (by positivity) hQ₁ hQ₂ bNew hcl

end ArithCoh.Jorgenson.Degeneration.TowerTorusArc
