module

public import RequestProject.Theta.Support.ReciprocityThetaMain

/-!
# Theta route to reciprocity, layer 5: **(R3) first/second-kind reciprocity**

With `u = ω(c_w)` (the normalised basis at `w` in the canonical chart) and `G_u(x) = ∂_u log θ(x)`,
the function `G_u(ℓ − e)` is multivalued with *additive* jumps `−2πi ⟨b, u⟩`, so its differential

  `φ = −d G_u(ℓ − e)`,   chart coefficient `secCoeff e u i z = −DG_u(ℓ − e)(ω(z))`,

is a single-valued meromorphic differential with periods `∫_γ φ = 2πi ⟨b, u⟩` exactly
(`SecondData.loop_period`): zero A-periods and `∫_{B_k} φ = 2πi u_k = 2πi ω_k(c_w)`.

For `e ≡ AJ(w) + κ₀ + AJ(Y)` with `Y` generic, the zeros of `θ(AJ(·) − e)` are `w + Y`, simple;
`G_u(L − e) = (z − c_w)⁻¹ + …` at `w` (since `∂_u θ = (θ ∘ L)′` there), and at the points of
`Y` the residue `∂_u θ(ℓ_y − e)` vanishes (`fderiv_theta_eq_zero_of_mem_Y`: `θ(ℓ_y − e_p) ≡ 0`
for `p` near `w` by Riemann's theorem). Hence `φ` has the single double pole `(z − c_w)⁻²` and
no residue, and the uniqueness argument of R2 gives **`NondegChainMarking.secondKindReciprocity`**.
-/

@[expose] public noncomputable section

open Set Complex Filter Matrix MeasureTheory
open scoped Topology Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta.Reciprocity

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Theta ArithCoh.Theta.NondegChainMarking

universe u w

/-! ### Local lemmas on quotients -/

theorem analyticAt_dslope {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) :
    AnalyticAt ℂ (dslope f c) c := by
  obtain ⟨p, hp⟩ := hf
  exact hp.has_fpower_series_dslope_fslope.analyticAt

theorem eq_mul_dslope {f : ℂ → ℂ} {c : ℂ} (hc : f c = 0) (z : ℂ) :
    f z = (z - c) * dslope f c z := by
  have := sub_smul_dslope f c z
  rw [hc, sub_zero, smul_eq_mul] at this
  exact this.symm

/-- A simple zero has non-zero derivative. -/
theorem deriv_ne_zero_of_order_one {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c)
    (h1 : analyticOrderAt f c = 1) : f c = 0 ∧ deriv f c ≠ 0 := by
  obtain ⟨g, hg, hgc, hfe⟩ := (hf.analyticOrderAt_eq_natCast (n := 1)).1 (by exact_mod_cast h1)
  have hfe' : f =ᶠ[𝓝 c] fun z => (z - c) * g z := by
    filter_upwards [hfe] with z hz
    simpa using hz
  refine ⟨by simpa using hfe'.self_of_nhds, ?_⟩
  have hd : HasDerivAt (fun z => (z - c) * g z) (1 * g c + (c - c) * deriv g c) c :=
    ((hasDerivAt_id c).sub_const c).mul hg.differentiableAt.hasDerivAt
  rw [hfe'.deriv_eq, hd.deriv]
  simpa using hgc

/-- `deriv` of a function agreeing with `F` on a punctured neighbourhood of `c`, where `F` is
differentiable on that punctured neighbourhood. -/
theorem deriv_eventuallyEq_punctured {f F : ℂ → ℂ} {c : ℂ} (h : f =ᶠ[𝓝[≠] c] F) :
    deriv f =ᶠ[𝓝[≠] c] deriv F := by
  rw [EventuallyEq, eventually_nhdsWithin_iff] at h ⊢
  obtain ⟨U, hU, hUo, hcU⟩ := _root_.eventually_nhds_iff.1 h
  filter_upwards [hUo.mem_nhds hcU] with w hw hwc
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [(hUo.inter isOpen_compl_singleton).mem_nhds ⟨hw, hwc⟩] with v hv
  exact hU v hv.1 hv.2

/-- **Removable quotient**: `N(c) = 0`, `f` with a simple zero. -/
theorem quot_removable {N f : ℂ → ℂ} {c : ℂ} (hN : AnalyticAt ℂ N c) (hf : AnalyticAt ℂ f c)
    (hf0 : f c = 0) (hf1 : deriv f c ≠ 0) (hN0 : N c = 0) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B c ∧ (fun z => N z / f z) =ᶠ[𝓝[≠] c] B := by
  have hh : AnalyticAt ℂ (dslope f c) c := analyticAt_dslope hf
  have hhc : dslope f c c ≠ 0 := by rw [dslope_same]; exact hf1
  refine ⟨fun z => dslope N c z / dslope f c z, (analyticAt_dslope hN).div hh hhc, ?_⟩
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [hh.continuousAt.eventually_ne hhc] with z hz hzc
  have hzc' : z - c ≠ 0 := sub_ne_zero.2 hzc
  rw [eq_mul_dslope hN0 z, eq_mul_dslope hf0 z]
  field_simp

/-- **Simple pole of the quotient with residue `1`**: `f` with a simple zero and `N(c) = f′(c)`. -/
theorem quot_pole {N f : ℂ → ℂ} {c : ℂ} (hN : AnalyticAt ℂ N c) (hf : AnalyticAt ℂ f c)
    (hf0 : f c = 0) (hf1 : deriv f c ≠ 0) (hNc : N c = deriv f c) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A c ∧
      (fun z => N z / f z) =ᶠ[𝓝[≠] c] fun z => (z - c)⁻¹ + A z := by
  set h := dslope f c
  have hh : AnalyticAt ℂ h c := analyticAt_dslope hf
  have hhc : h c ≠ 0 := by simp only [h]; rw [dslope_same]; exact hf1
  refine ⟨fun z => (dslope N c z - dslope h c z) / h z,
    ((analyticAt_dslope hN).sub (analyticAt_dslope hh)).div hh hhc, ?_⟩
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [hh.continuousAt.eventually_ne hhc] with z hz hzc
  have hzc' : z - c ≠ 0 := sub_ne_zero.2 hzc
  have e1 : N z = N c + (z - c) * dslope N c z := by
    have := sub_smul_dslope N c z; rw [smul_eq_mul] at this; linear_combination -this
  have e2 : h z = h c + (z - c) * dslope h c z := by
    have := sub_smul_dslope h c z; rw [smul_eq_mul] at this; linear_combination -this
  have e3 : f z = (z - c) * h z := eq_mul_dslope hf0 z
  have hhc' : h c = deriv f c := dslope_same f c
  have hNz : N z = h z + (z - c) * (dslope N c z - dslope h c z) := by
    rw [e1, e2, hNc, ← hhc']
    ring
  rw [e3, hNz]
  field_simp

/-! ### The function `G_u = ∂_u log θ` -/

variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-- `G_u(x) = ∂_u log θ(x)`. -/
def thetaG (Ω : Matrix κ κ ℂ) (u x : κ → ℂ) : ℂ := thetaLogDeriv Ω x u

theorem differentiableAt_thetaG {Ω : Matrix κ κ ℂ} (hΩ : IsSiegel Ω) (u : κ → ℂ) {x : κ → ℂ}
    (hx : riemannTheta Ω x ≠ 0) : DifferentiableAt ℂ (thetaG Ω u) x := by
  have : thetaG Ω u = fun x => fderiv ℂ (riemannTheta Ω) x u * (riemannTheta Ω x)⁻¹ := by
    funext x; simp [thetaG, thetaLogDeriv, div_eq_mul_inv]
  rw [this]
  exact ((differentiable_fderiv_riemannTheta_apply hΩ.2 u) x).mul
    (((riemannTheta_differentiable hΩ.2) x).inv hx)

/-- **`DG_u` is lattice invariant** (the jump of `G_u` is a constant). -/
theorem fderiv_thetaG_add_lattice {Ω : Matrix κ κ ℂ} (hΩ : IsSiegel Ω) (u : κ → ℂ) (a b : κ → ℤ)
    {x : κ → ℂ} (hx : riemannTheta Ω x ≠ 0) :
    fderiv ℂ (thetaG Ω u) (x + (intVec a + Ω *ᵥ intVec b)) = fderiv ℂ (thetaG Ω u) x := by
  set v := intVec a + Ω *ᵥ intVec b
  have hev : thetaG Ω u =ᶠ[𝓝 (x + v)]
      fun y => thetaG Ω u (y + -v) - 2 * π * I * thetaPair (intVec b) u := by
    have hc : ContinuousAt (fun y => riemannTheta Ω (y + -v)) (x + v) :=
      (riemannTheta_continuous hΩ.2).continuousAt.comp (continuous_add_right _).continuousAt
    have hne : riemannTheta Ω (x + v + -v) ≠ 0 := by rwa [add_neg_cancel_right]
    filter_upwards [hc.eventually_ne hne] with y hy
    have := thetaLogDeriv_add_lattice hΩ a b (y + -v) u hy
    rw [neg_add_cancel_right] at this
    exact this
  rw [hev.fderiv_eq, fderiv_sub_const, fderiv_comp_add_right, add_neg_cancel_right]

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

variable (m : NondegChainMarking S κ) (p₀ : M)

/-- `DG_u(ℓ − e)(v)` on the chosen lift. -/
def secLog (e u : κ → ℂ) (x : M) (v : κ → ℂ) : ℂ :=
  fderiv ℂ (thetaG m.periodMatrix u) (ajLift m p₀ x - e) v

/-- The chart coefficient of `−d G_u(ℓ − e)`. -/
def secCoeff (e u : κ → ℂ) (i : S.ι) (z : ℂ) : ℂ :=
  -secLog m p₀ e u ((S.chart i).symm z) (omegaVec m i z)

variable {m p₀}

theorem secLog_eq_of_lift (e u : κ → ℂ) {x : M} {ℓ : κ → ℂ}
    (hℓ : Jac.mk _ ℓ = m.abelJacobi p₀ x) (h1 : riemannTheta m.periodMatrix (ℓ - e) ≠ 0)
    (v : κ → ℂ) :
    secLog m p₀ e u x v = fderiv ℂ (thetaG m.periodMatrix u) (ℓ - e) v := by
  have hv : ajLift m p₀ x - ℓ ∈ periodLattice m.periodMatrix :=
    (Jac.mk_eq_mk_iff _ _ _).1 ((mk_ajLift m p₀ x).trans hℓ.symm)
  obtain ⟨a, b, hab⟩ := (mem_periodLattice_iff _ _).1 hv
  have e1 : ajLift m p₀ x - e = (ℓ - e) + (intVec a + m.periodMatrix *ᵥ intVec b) := by
    rw [← hab]; abel
  unfold secLog
  rw [e1, fderiv_thetaG_add_lattice m.isSiegel u a b h1]

theorem secCoeff_cocycle (e u : κ → ℂ) {i j : S.ι} {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    secCoeff m p₀ e u i z =
      deriv (transition S.chart i j) z * secCoeff m p₀ e u j (transition S.chart i j z) := by
  unfold secCoeff secLog
  rw [symm_transition hz, omegaVec_cocycle hz, map_smul, smul_eq_mul]
  ring

/-- **On a holomorphic lift**, `secCoeff = −(G_u ∘ (L − e))′`. -/
theorem secCoeff_eq_deriv (e u : κ → ℂ) {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (hL : m.IsAJLiftChain p₀ i U L) (hd : ∀ w ∈ U, HasDerivAt L (omegaVec m i w) w) {w : ℂ}
    (hw : w ∈ U) (h1 : riemannTheta m.periodMatrix (L w - e) ≠ 0) :
    secCoeff m p₀ e u i w = -deriv (fun z => thetaG m.periodMatrix u (L z - e)) w := by
  unfold secCoeff
  rw [secLog_eq_of_lift e u (hL.mk_eq hw) h1]
  have := ((differentiableAt_thetaG m.isSiegel u h1).hasFDerivAt).comp_hasDerivAt w
    ((hd w hw).sub_const e)
  rw [show (fun z => thetaG m.periodMatrix u (L z - e)) =
    (thetaG m.periodMatrix u ∘ fun z => L z - e) from rfl, this.deriv]

theorem analyticAt_thetaG_comp (e u : κ → ℂ) {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (hL : m.IsAJLiftChain p₀ i U L) {z : ℂ} (hz : z ∈ U) :
    AnalyticAt ℂ (fun w => fderiv ℂ (riemannTheta m.periodMatrix) (L w - e) u) z := by
  have hd : DifferentiableOn ℂ (fun w => fderiv ℂ (riemannTheta m.periodMatrix) (L w - e) u) U :=
    fun w hw => ((differentiable_fderiv_riemannTheta_apply m.isSiegel.2 u) _).comp_differentiableWithinAt
      w ((hL.differentiableOn w hw).sub_const e)
  exact hd.analyticAt (hL.isOpen.mem_nhds hz)

/-- Analyticity of `secCoeff` off the zeros. -/
theorem analyticAt_secCoeff {e : κ → ℂ} (u : κ → ℂ) {i : S.ι} {z : ℂ}
    (hz : z ∈ (S.chart i).target) (h1 : (S.chart i).symm z ∉ m.thetaZeros p₀ e) :
    AnalyticAt ℂ (secCoeff m p₀ e u i) z := by
  obtain ⟨r, hr, L, hL, hd⟩ := exists_lift_ball (m := m) (p₀ := p₀) i hz
  have hz0 : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hf1 := hL.analyticAt_theta e hz0
  have hn1 : riemannTheta m.periodMatrix (L z - e) ≠ 0 := (theta_ne_zero_iff_notMem hL hz0).2 h1
  have hq : AnalyticAt ℂ (fun w => thetaG m.periodMatrix u (L w - e)) z :=
    (analyticAt_thetaG_comp e u hL hz0).div hf1 hn1
  refine hq.deriv.neg.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz0, hf1.continuousAt.eventually_ne hn1] with w hw hw1
  exact (secCoeff_eq_deriv e u hL hd hw hw1).symm

/-! ### The second-kind differential -/

/-- The data making `secCoeff` a second-kind differential with the single double pole at `w`. -/
structure SecondData (m : NondegChainMarking S κ) (p₀ : M) where
  w : M
  Yset : Finset M
  e : κ → ℂ
  hwY : w ∉ Yset
  he : e ∈ m.goodSet p₀
  zeros : ∀ x, x ∈ m.thetaZeros p₀ e ↔ x = w ∨ x ∈ Yset
  ord : ∀ x, (x = w ∨ x ∈ Yset) → m.thetaPullbackOrderChain p₀ e x = 1
  vanish : ∀ y ∈ Yset, ∀ ℓ : κ → ℂ, Jac.mk _ ℓ = m.abelJacobi p₀ y →
    fderiv ℂ (riemannTheta m.periodMatrix) (ℓ - e) (omegaVec m (atlasChartIdx S w) (ctr S w)) = 0

namespace SecondData

variable (D : SecondData m p₀)

/-- The direction `u = ω(c_w)`. -/
def u : κ → ℂ := omegaVec m (atlasChartIdx S D.w) (ctr S D.w)

open scoped Classical in
/-- The pole set `{w} ∪ Y`. -/
def poles : Finset M := insert D.w D.Yset

theorem mem_poles {x : M} : x ∈ D.poles ↔ x = D.w ∨ x ∈ D.Yset := by
  classical
  simp [poles]

theorem notMem_zeros {x : M} (hx : x ∉ D.poles) : x ∉ m.thetaZeros p₀ D.e := by
  rw [D.mem_poles] at hx
  intro h
  exact hx ((D.zeros x).1 h)

open scoped Classical in
/-- The local expansion at a point of the pole set, in its canonical chart. -/
theorem local_expansion {x : M} (hx : x ∈ D.poles) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (ctr S x) ∧
      ∀ᶠ z in 𝓝[≠] (ctr S x), secCoeff m p₀ D.e D.u (atlasChartIdx S x) z =
        (if x = D.w then 1 else 0) * ((z - ctr S x) ^ 2)⁻¹ + 0 * (z - ctr S x)⁻¹ + G z := by
  classical
  set j := atlasChartIdx S x
  set c := ctr S x
  have hxs : x ∈ (S.chart j).source := mem_atlasChartIdx S x
  have hz : c ∈ (S.chart j).target := (S.chart j).map_source hxs
  have hsx : (S.chart j).symm c = x := (S.chart j).left_inv hxs
  obtain ⟨r, hr, L, hL, hd⟩ := exists_lift_ball (m := m) (p₀ := p₀) j hz
  have hc0 : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  set f := fun v => riemannTheta m.periodMatrix (L v - D.e)
  set N := fun v => fderiv ℂ (riemannTheta m.periodMatrix) (L v - D.e) D.u
  have hf : AnalyticAt ℂ f c := hL.analyticAt_theta D.e hc0
  have hN : AnalyticAt ℂ N c := analyticAt_thetaG_comp D.e D.u hL hc0
  have hord : analyticOrderAt f c = 1 := by
    have := thetaPullbackOrderChain_eq (m := m) (p₀ := p₀) D.e x hL hc0
    rw [← this, D.ord x ((D.mem_poles).1 hx)]
  obtain ⟨hf0, hf1⟩ := deriv_ne_zero_of_order_one hf hord
  have hderiv : deriv f c = fderiv ℂ (riemannTheta m.periodMatrix) (L c - D.e)
      (omegaVec m j c) := (hL.hasDerivAt_theta hd D.e hc0).deriv
  -- `secCoeff = −(N/f)′` on the punctured disc
  have hsec : secCoeff m p₀ D.e D.u j =ᶠ[𝓝[≠] c] fun z => -deriv (fun v => N v / f v) z := by
    have hiso : ∀ᶠ z in 𝓝[≠] c, f z ≠ 0 := by
      rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
      · exact absurd (analyticOrderAt_eq_top.2 h0) (by rw [hord]; simp)
      · exact h0
    filter_upwards [hiso, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hc0)] with z hz1 hz2
    exact secCoeff_eq_deriv D.e D.u hL hd hz2 hz1
  by_cases hxw : x = D.w
  · -- the double pole at `w`
    have hNc : N c = deriv f c := by
      rw [hderiv]
      simp only [N, u, hxw, c, j]
    obtain ⟨A, hA, hev⟩ := quot_pole hN hf hf0 hf1 hNc
    refine ⟨fun z => -deriv A z, hA.deriv.neg, ?_⟩
    have hd' := deriv_eventuallyEq_punctured hev
    have hA' : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ A z :=
      hA.eventually_analyticAt.mono fun z hz => hz.differentiableAt
    filter_upwards [hsec, hd', nhdsWithin_le_nhds hA', self_mem_nhdsWithin] with z h1 h2 h3 h4
    rw [h1, h2, if_pos hxw]
    have hzc : z - c ≠ 0 := sub_ne_zero.2 h4
    have hinv : HasDerivAt (fun v => (v - c)⁻¹) (-((z - c) ^ 2)⁻¹) z := by
      have := ((hasDerivAt_id z).sub_const c).inv hzc
      simpa [div_eq_mul_inv] using this
    have hsum : HasDerivAt (fun v => (v - c)⁻¹ + A v) (-((z - c) ^ 2)⁻¹ + deriv A z) z :=
      hinv.add h3.hasDerivAt
    rw [hsum.deriv]
    ring
  · -- a removable point of `Y`
    have hxY : x ∈ D.Yset := ((D.mem_poles).1 hx).resolve_left hxw
    have hN0 : N c = 0 := D.vanish x hxY (L c) (by rw [hL.mk_eq hc0, hsx])
    obtain ⟨B, hB, hev⟩ := quot_removable hN hf hf0 hf1 hN0
    refine ⟨fun z => -deriv B z, hB.deriv.neg, ?_⟩
    filter_upwards [hsec, deriv_eventuallyEq_punctured hev] with z h1 h2
    rw [h1, h2, if_neg hxw]
    ring

open scoped Classical in
/-- **The second-kind differential** `−d ∂_u log θ(ℓ − e)`. -/
def mero : MeroDiff S where
  coeff := secCoeff m p₀ D.e D.u
  poles := D.poles
  holOn := ⟨fun i z hz hw => analyticAt_secCoeff D.u hz (D.notMem_zeros hw),
    fun i j z hz _ => secCoeff_cocycle D.e D.u hz⟩
  res _ := 0
  dbl x := if x = D.w then 1 else 0
  principal x hx := D.local_expansion hx

theorem mero_poles : D.mero.poles = D.poles := rfl

/-! ### Periods -/

/-- **The period along a segment**: `∫_γ φ = −(G_u(ℓ₀ + ∫_γ ω − e) − G_u(ℓ₀ − e))`. -/
theorem segment_int (i : S.ι) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target)
    (hav : ∀ t ∈ Icc (0 : ℝ) 1, (S.chart i).symm (γ t) ∉ D.poles) {ℓ₀ : κ → ℂ}
    (hℓ₀ : Jac.mk _ ℓ₀ = m.abelJacobi p₀ ((S.chart i).symm (γ 0))) :
    ∫ t in (0 : ℝ)..1, deriv γ t * D.mero.coeff i (γ t) =
      -(thetaG m.periodMatrix D.u (ℓ₀ + segInt m i γ 1 - D.e) -
        thetaG m.periodMatrix D.u (ℓ₀ - D.e)) := by
  have hmem' : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (S.chart i).target := fun t ht =>
    hmem (by rwa [uIcc_of_le zero_le_one])
  set ψ := fun t => -(deriv γ t * secCoeff m p₀ D.e D.u i (γ t))
  have hψ : ContinuousOn ψ (Icc 0 1) := by
    refine ((hγ.continuous_deriv le_rfl).continuousOn.mul ?_).neg
    intro t ht
    exact ((analyticAt_secCoeff D.u (hmem' t ht) (D.notMem_zeros (hav t ht))).continuousAt.comp
      hγ.continuous.continuousAt).continuousWithinAt
  set lam := fun t => ℓ₀ + segInt m i γ t
  have hg : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => thetaG m.periodMatrix D.u (lam t - D.e)) (ψ t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hlift := mk_segLift i hγ hmem hℓ₀ ht
    have h1 := theta_ne_zero_of_lift hlift (D.notMem_zeros (hav t ht))
    have hlamd : HasDerivAt lam (fun l => segIntegrand m i γ l t) t :=
      (hasDerivAt_segInt i hγ hmem t).const_add ℓ₀
    have hV : (fun l => segIntegrand m i γ l t) = deriv γ t • omegaVec m i (γ t) := by
      funext l
      rw [segIntegrand_of_mem i γ l ht]
      rfl
    have := HasFDerivAt.comp_hasDerivAt (f := fun s => lam s - D.e) t
      (((differentiableAt_thetaG m.isSiegel D.u h1).hasFDerivAt).restrictScalars ℝ)
      (hlamd.sub_const D.e)
    rw [ContinuousLinearMap.coe_restrictScalars', hV, map_smul, smul_eq_mul] at this
    convert this using 1
    have hs := secLog_eq_of_lift D.e D.u hlift h1 (omegaVec m i (γ t))
    simp only [ψ, secCoeff]
    rw [hs]
    ring
  have hint : IntervalIntegrable ψ volume 0 1 :=
    (hψ.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hint
  have h0 : lam 0 = ℓ₀ := by
    simp only [lam]
    have : segInt m i γ 0 = 0 := by
      funext l; simp [segInt]
    rw [this, add_zero]
  rw [h0] at this
  have hneg : ∫ t in (0 : ℝ)..1, deriv γ t * D.mero.coeff i (γ t) = -∫ t in (0 : ℝ)..1, ψ t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [ψ, neg_neg]
    rfl
  rw [hneg, this]

/-- **The period along a chart chain** (and the lift property). -/
theorem chain_int : ∀ (n : ℕ) (C : ChartChain S n), D.mero.AvoidsPoles C →
    ∀ ℓ₀ : κ → ℂ, Jac.mk _ ℓ₀ = m.abelJacobi p₀ C.start →
    Jac.mk _ (ℓ₀ + abelJacobiVec m.normalizedBasis C) = m.abelJacobi p₀ C.finish ∧
      D.mero.chainIntegral C =
        -(thetaG m.periodMatrix D.u (ℓ₀ + abelJacobiVec m.normalizedBasis C - D.e) -
          thetaG m.periodMatrix D.u (ℓ₀ - D.e)) := by
  have hsegvec : ∀ (n : ℕ) (C : ChartChain S n) (k : Fin (n + 1)),
      segInt m (C.index k) (C.curve k) 1 = fun l =>
        period (holFormToDifferential S (m.normalizedBasis l)) (C.index k) (C.curve k) := by
    intro n C k
    funext l
    rw [segInt_eq _ _ ⟨zero_le_one, le_rfl⟩]
    rfl
  intro n
  induction n with
  | zero =>
    intro C hC ℓ₀ hℓ₀
    have hv : abelJacobiVec m.normalizedBasis C = segInt m (C.index 0) (C.curve 0) 1 := by
      rw [hsegvec]
      funext l
      change ∑ _k : Fin 1, _ = _
      rw [Fin.sum_univ_one]
      rfl
    have hci : D.mero.chainIntegral C =
        ∫ t in (0 : ℝ)..1, deriv (C.curve 0) t * D.mero.coeff (C.index 0) (C.curve 0 t) := by
      simp [MeroDiff.chainIntegral]
    rw [hv, hci]
    exact ⟨mk_segLift _ (C.smooth 0) (C.mem 0) hℓ₀ ⟨zero_le_one, le_rfl⟩,
      D.segment_int _ (C.smooth 0) (C.mem 0) (hC 0) hℓ₀⟩
  | succ n ih =>
    intro C hC ℓ₀ hℓ₀
    set T := truncChain C
    have hT : D.mero.AvoidsPoles T := fun k => hC k.castSucc
    obtain ⟨h1, h2⟩ := ih T hT ℓ₀ hℓ₀
    set ℓ₁ := ℓ₀ + abelJacobiVec m.normalizedBasis T
    have hjoin : T.finish = (S.chart (C.index (Fin.last (n + 1)))).symm
        (C.curve (Fin.last (n + 1)) 0) := C.join (Fin.last n)
    rw [hjoin] at h1
    have h3 := mk_segLift _ (C.smooth (Fin.last (n + 1))) (C.mem _) h1 ⟨zero_le_one, le_rfl⟩
    have h4 := D.segment_int _ (C.smooth (Fin.last (n + 1))) (C.mem _) (hC _) h1
    have hv : abelJacobiVec m.normalizedBasis C =
        abelJacobiVec m.normalizedBasis T + segInt m (C.index (Fin.last (n + 1)))
          (C.curve (Fin.last (n + 1))) 1 := by
      rw [hsegvec]
      funext l
      simp only [abelJacobiVec, Pi.add_apply]
      exact truncChain_integral C _
    have hci : D.mero.chainIntegral C = D.mero.chainIntegral T +
        ∫ t in (0 : ℝ)..1, deriv (C.curve (Fin.last (n + 1))) t *
          D.mero.coeff (C.index (Fin.last (n + 1))) (C.curve (Fin.last (n + 1)) t) := by
      unfold MeroDiff.chainIntegral
      rw [Fin.sum_univ_castSucc]
      rfl
    have hassoc : ℓ₀ + abelJacobiVec m.normalizedBasis C =
        ℓ₁ + segInt m (C.index (Fin.last (n + 1))) (C.curve (Fin.last (n + 1))) 1 := by
      rw [hv, add_assoc]
    rw [hassoc]
    refine ⟨h3, ?_⟩
    rw [hci, h2, h4]
    ring

/-- **The period along a closed loop** with `∫_γ ω = a + Ωb` is `2πi ⟨b, u⟩`. -/
theorem loop_period (γ : ChartLoop S) (hγ : D.mero.AvoidsPoles γ.chain) (a b : κ → ℤ)
    (hab : abelJacobiVec m.normalizedBasis γ.chain = intVec a + m.periodMatrix *ᵥ intVec b) :
    D.mero.chainIntegral γ.chain = 2 * π * I * thetaPair (intVec b) D.u := by
  obtain ⟨ℓ₀, hℓ₀⟩ := Jac.mk_surjective _ (m.abelJacobi p₀ γ.chain.start)
  obtain ⟨-, h2⟩ := D.chain_int _ γ.chain hγ ℓ₀ hℓ₀
  have hst : γ.chain.start ∉ D.poles := hγ 0 0 ⟨le_rfl, zero_le_one⟩
  have h1 := theta_ne_zero_of_lift hℓ₀ (D.notMem_zeros hst)
  rw [h2, hab]
  have : ℓ₀ + (intVec a + m.periodMatrix *ᵥ intVec b) - D.e =
      (ℓ₀ - D.e) + (intVec a + m.periodMatrix *ᵥ intVec b) := by abel
  rw [this]
  unfold thetaG
  rw [thetaLogDeriv_add_lattice m.isSiegel a b _ _ h1]
  ring

end SecondData

end ArithCoh.Theta.Reciprocity
