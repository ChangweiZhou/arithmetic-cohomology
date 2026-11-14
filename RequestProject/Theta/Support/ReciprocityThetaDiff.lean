module

public import RequestProject.Theta.Support.ReciprocityThetaRemovable
public import RequestProject.Theta.Support.ReciprocityThetaGeneric

/-!
# Theta route to reciprocity, layer 2: the third-kind differential `d log [θ(ℓ − e)/θ(ℓ − e')]`

For `e, e' ∈ ℂ^g` the chart coefficient

  `rawCoeff e e' i z = ∂_{ω(z)} log θ(ℓ − e) − ∂_{ω(z)} log θ(ℓ − e')`,   `ℓ` a lift of `AJ(φᵢ⁻¹ z)`,

is well defined (the jumps `−2πi ⟨b, ω⟩` of the two logarithmic derivatives cancel,
`rawLog_eq_of_lift`), satisfies the cocycle of a differential (`rawCoeff_cocycle`) and on a
holomorphic lift `L` equals `f₁′/f₁ − f₂′/f₂`, `fₖ = θ(L − eₖ)` (`rawCoeff_eq_logDeriv`).

* `logDeriv_order_zero`, `logDeriv_order_one`: the principal part of `f′/f` at a zero of order
  `0`, `1`;
* **`thetaThird`**: when the zeros of `θ(AJ(·) − e)` are `p, Y₁, …` and those of
  `θ(AJ(·) − e')` are `q, Y₁, …`, all simple, `(2πi)⁻¹ rawCoeff` is a `MeroDiff` with poles
  `{p, q} ∪ Y`, residues `±(2πi)⁻¹` at `p, q`, `0` at `Y`, no double poles.
-/

@[expose] public noncomputable section

open Set Complex Filter Matrix
open scoped Topology Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta.Reciprocity

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Theta ArithCoh.Theta.NondegChainMarking

universe u w

/-! ### Logarithmic derivatives at zeros of order `0` and `1` -/

theorem logDeriv_order_zero {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (hc : f c ≠ 0) :
    AnalyticAt ℂ (fun w => deriv f w / f w) c :=
  hf.deriv.div hf hc

theorem logDeriv_order_one {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c)
    (h1 : analyticOrderAt f c = 1) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧
      ∀ᶠ w in 𝓝[≠] c, f w ≠ 0 ∧ deriv f w / f w = (w - c)⁻¹ + G w := by
  obtain ⟨h, hh, hc, hfe⟩ := (hf.analyticOrderAt_eq_natCast (n := 1)).1 (by exact_mod_cast h1)
  refine ⟨fun w => deriv h w / h w, hh.deriv.div hh hc, ?_⟩
  have hne : ∀ᶠ w in 𝓝 c, h w ≠ 0 := hh.continuousAt.eventually_ne hc
  obtain ⟨U, hU, hUo, hcU⟩ := _root_.eventually_nhds_iff.1
    (hfe.and (hne.and hh.eventually_analyticAt))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hUo.mem_nhds hcU] with w hw hwc
  have hwc' : w - c ≠ 0 := sub_ne_zero.2 hwc
  have hfeq : f =ᶠ[𝓝 w] fun v => (v - c) * h v := by
    filter_upwards [hUo.mem_nhds hw] with v hv
    simpa using (hU v hv).1
  have hd : HasDerivAt (fun v => (v - c) * h v) (1 * h w + (w - c) * deriv h w) w :=
    ((hasDerivAt_id w).sub_const c).mul (hU w hw).2.2.differentiableAt.hasDerivAt
  have hfw : f w = (w - c) * h w := hfeq.self_of_nhds
  have hhw : h w ≠ 0 := (hU w hw).2.1
  refine ⟨by rw [hfw]; exact mul_ne_zero hwc' hhw, ?_⟩
  rw [hfeq.deriv_eq, hd.deriv, hfw]
  field_simp

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

variable (m : NondegChainMarking S κ) (p₀ : M)

/-- A chosen lift of `AJ(x)`. -/
def ajLift (x : M) : κ → ℂ := (Jac.mk_surjective _ (m.abelJacobi p₀ x)).choose

theorem mk_ajLift (x : M) : Jac.mk _ (ajLift m p₀ x) = m.abelJacobi p₀ x :=
  (Jac.mk_surjective _ (m.abelJacobi p₀ x)).choose_spec

/-- The difference of logarithmic derivatives, on the chosen lift. -/
def rawLog (e e' : κ → ℂ) (x : M) (u : κ → ℂ) : ℂ :=
  thetaLogDeriv m.periodMatrix (ajLift m p₀ x - e) u -
    thetaLogDeriv m.periodMatrix (ajLift m p₀ x - e') u

/-- The vector `(ωₗ)ₗ` of coefficients of the normalised basis in a chart. -/
def omegaVec (i : S.ι) (z : ℂ) : κ → ℂ := fun l => (m.normalizedBasis l).1 i z

/-- The chart coefficient of `d log [θ(ℓ − e)/θ(ℓ − e')]`. -/
def rawCoeff (e e' : κ → ℂ) (i : S.ι) (z : ℂ) : ℂ :=
  rawLog m p₀ e e' ((S.chart i).symm z) (omegaVec m i z)

variable {m p₀}

theorem thetaLogDeriv_smul (Ω : Matrix κ κ ℂ) (z : κ → ℂ) (c : ℂ) (u : κ → ℂ) :
    thetaLogDeriv Ω z (c • u) = c * thetaLogDeriv Ω z u := by
  unfold thetaLogDeriv
  rw [map_smul, smul_eq_mul, mul_div_assoc]

/-- **Lift independence.** -/
theorem rawLog_eq_of_lift (e e' : κ → ℂ) {x : M} {ℓ : κ → ℂ}
    (hℓ : Jac.mk _ ℓ = m.abelJacobi p₀ x) (h1 : riemannTheta m.periodMatrix (ℓ - e) ≠ 0)
    (h2 : riemannTheta m.periodMatrix (ℓ - e') ≠ 0) (u : κ → ℂ) :
    rawLog m p₀ e e' x u =
      thetaLogDeriv m.periodMatrix (ℓ - e) u - thetaLogDeriv m.periodMatrix (ℓ - e') u := by
  have hv : ajLift m p₀ x - ℓ ∈ periodLattice m.periodMatrix :=
    (Jac.mk_eq_mk_iff _ _ _).1 ((mk_ajLift m p₀ x).trans hℓ.symm)
  obtain ⟨a, b, hab⟩ := (mem_periodLattice_iff _ _).1 hv
  have e1 : ajLift m p₀ x - e = (ℓ - e) + (intVec a + m.periodMatrix *ᵥ intVec b) := by
    rw [← hab]; abel
  have e2 : ajLift m p₀ x - e' = (ℓ - e') + (intVec a + m.periodMatrix *ᵥ intVec b) := by
    rw [← hab]; abel
  unfold rawLog
  rw [e1, e2, thetaLogDeriv_add_lattice m.isSiegel a b _ u h1,
    thetaLogDeriv_add_lattice m.isSiegel a b _ u h2]
  ring

theorem rawLog_smul (e e' : κ → ℂ) (x : M) (c : ℂ) (u : κ → ℂ) :
    rawLog m p₀ e e' x (c • u) = c * rawLog m p₀ e e' x u := by
  unfold rawLog
  rw [thetaLogDeriv_smul, thetaLogDeriv_smul]
  ring

theorem omegaVec_cocycle {i j : S.ι} {z : ℂ} (hz : z ∈ (transition S.chart i j).source) :
    omegaVec m i z = deriv (transition S.chart i j) z • omegaVec m j (transition S.chart i j z) := by
  funext l
  simp only [omegaVec, Pi.smul_apply, smul_eq_mul]
  exact holForm_cocycle _ hz

/-- **The cocycle of a differential.** -/
theorem rawCoeff_cocycle (e e' : κ → ℂ) {i j : S.ι} {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    rawCoeff m p₀ e e' i z =
      deriv (transition S.chart i j) z * rawCoeff m p₀ e e' j (transition S.chart i j z) := by
  unfold rawCoeff
  rw [symm_transition hz, omegaVec_cocycle hz, rawLog_smul]

/-- **On a holomorphic lift**, `rawCoeff = f₁′/f₁ − f₂′/f₂`. -/
theorem rawCoeff_eq_logDeriv (e e' : κ → ℂ) {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (hL : m.IsAJLiftChain p₀ i U L) (hd : ∀ w ∈ U, HasDerivAt L (omegaVec m i w) w) {w : ℂ}
    (hw : w ∈ U) (h1 : riemannTheta m.periodMatrix (L w - e) ≠ 0)
    (h2 : riemannTheta m.periodMatrix (L w - e') ≠ 0) :
    rawCoeff m p₀ e e' i w =
      deriv (fun v => riemannTheta m.periodMatrix (L v - e)) w /
          riemannTheta m.periodMatrix (L w - e) -
        deriv (fun v => riemannTheta m.periodMatrix (L v - e')) w /
          riemannTheta m.periodMatrix (L w - e') := by
  unfold rawCoeff
  rw [rawLog_eq_of_lift e e' (hL.mk_eq hw) h1 h2, (hL.hasDerivAt_theta hd e hw).deriv,
    (hL.hasDerivAt_theta hd e' hw).deriv]
  rfl

/-- A holomorphic lift on a ball around any chart point. -/
theorem exists_lift_ball (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) :
    ∃ r > 0, ∃ L : ℂ → κ → ℂ, m.IsAJLiftChain p₀ i (Metric.ball z r) L ∧
      ∀ w ∈ Metric.ball z r, HasDerivAt L (omegaVec m i w) w :=
  m.exists_isAJLiftChain_ball p₀ i hz

theorem theta_ne_zero_iff_notMem {e : κ → ℂ} {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (hL : m.IsAJLiftChain p₀ i U L) {w : ℂ} (hw : w ∈ U) :
    riemannTheta m.periodMatrix (L w - e) ≠ 0 ↔ (S.chart i).symm w ∉ m.thetaZeros p₀ e := by
  rw [Ne, hL.theta_eq_zero_iff e hw]
  rfl

/-- **Analyticity off the zeros.** -/
theorem analyticAt_rawCoeff {e e' : κ → ℂ} {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target)
    (h1 : (S.chart i).symm z ∉ m.thetaZeros p₀ e) (h2 : (S.chart i).symm z ∉ m.thetaZeros p₀ e') :
    AnalyticAt ℂ (rawCoeff m p₀ e e' i) z := by
  obtain ⟨r, hr, L, hL, hd⟩ := exists_lift_ball (m := m) (p₀ := p₀) i hz
  have hz0 : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hf1 := hL.analyticAt_theta e hz0
  have hf2 := hL.analyticAt_theta e' hz0
  have hn1 : riemannTheta m.periodMatrix (L z - e) ≠ 0 := (theta_ne_zero_iff_notMem hL hz0).2 h1
  have hn2 : riemannTheta m.periodMatrix (L z - e') ≠ 0 := (theta_ne_zero_iff_notMem hL hz0).2 h2
  refine ((logDeriv_order_zero hf1 hn1).sub (logDeriv_order_zero hf2 hn2)).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz0, hf1.continuousAt.eventually_ne hn1,
    hf2.continuousAt.eventually_ne hn2] with w hw hw1 hw2
  exact (rawCoeff_eq_logDeriv e e' hL hd hw hw1 hw2).symm

/-- **The principal part of `rawCoeff`** at a point where the orders are `a, b ∈ {0, 1}`. -/
theorem rawCoeff_principal {e e' : κ → ℂ} {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target)
    {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hoa : m.thetaPullbackOrderChain p₀ e ((S.chart i).symm z) = a)
    (hob : m.thetaPullbackOrderChain p₀ e' ((S.chart i).symm z) = b) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧
      rawCoeff m p₀ e e' i =ᶠ[𝓝[≠] z] fun w => ((a : ℂ) - b) * (w - z)⁻¹ + G w := by
  obtain ⟨r, hr, L, hL, hd⟩ := exists_lift_ball (m := m) (p₀ := p₀) i hz
  have hz0 : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  set f₁ := fun v => riemannTheta m.periodMatrix (L v - e)
  set f₂ := fun v => riemannTheta m.periodMatrix (L v - e')
  have hf1 : AnalyticAt ℂ f₁ z := hL.analyticAt_theta e hz0
  have hf2 : AnalyticAt ℂ f₂ z := hL.analyticAt_theta e' hz0
  have hxs : (S.chart i).symm z ∈ (S.chart i).source := (S.chart i).map_target hz
  have hcz : S.chart i ((S.chart i).symm z) = z := (S.chart i).right_inv hz
  have hord1 : analyticOrderAt f₁ z = a := by
    have := thetaPullbackOrderChain_eq_of_chart (m := m) (p₀ := p₀) e hxs hL (by rwa [hcz])
    rw [hcz] at this
    rw [← this, hoa]
  have hord2 : analyticOrderAt f₂ z = b := by
    have := thetaPullbackOrderChain_eq_of_chart (m := m) (p₀ := p₀) e' hxs hL (by rwa [hcz])
    rw [hcz] at this
    rw [← this, hob]
  -- each log-derivative has the form `k (w − z)⁻¹ + G`, with `f ≠ 0` on the punctured disc
  have hloc : ∀ {f : ℂ → ℂ} {k : ℕ}, AnalyticAt ℂ f z → k ≤ 1 → analyticOrderAt f z = k →
      ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 ∧
        deriv f w / f w = (k : ℂ) * (w - z)⁻¹ + G w := by
    intro f k hf hk hko
    interval_cases k
    · have hc : f z ≠ 0 := by
        rw [Nat.cast_zero, hf.analyticOrderAt_eq_zero] at hko; exact hko
      refine ⟨fun w => deriv f w / f w, logDeriv_order_zero hf hc, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (hf.continuousAt.eventually_ne hc)] with w hw
      exact ⟨hw, by simp⟩
    · obtain ⟨G, hG, hev⟩ := logDeriv_order_one hf (by exact_mod_cast hko)
      exact ⟨G, hG, by filter_upwards [hev] with w hw; exact ⟨hw.1, by rw [hw.2]; simp⟩⟩
  obtain ⟨G₁, hG₁, hev₁⟩ := hloc hf1 ha hord1
  obtain ⟨G₂, hG₂, hev₂⟩ := hloc hf2 hb hord2
  refine ⟨fun w => G₁ w - G₂ w, hG₁.sub hG₂, ?_⟩
  filter_upwards [hev₁, hev₂, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz0)] with w hw1 hw2 hw
  rw [rawCoeff_eq_logDeriv e e' hL hd hw hw1.1 hw2.1]
  change deriv f₁ w / f₁ w - deriv f₂ w / f₂ w = _
  rw [hw1.2, hw2.2]
  ring

/-! ### The third-kind differential -/

/-- The data making `(2πi)⁻¹ rawCoeff` a third-kind differential with poles `p, q` (and removable
poles at the common zeros `Y`). -/
structure ThirdData (m : NondegChainMarking S κ) (p₀ : M) where
  p : M
  q : M
  Yset : Finset M
  e : κ → ℂ
  e' : κ → ℂ
  hpq : p ≠ q
  hpY : p ∉ Yset
  hqY : q ∉ Yset
  he : e ∈ m.goodSet p₀
  he' : e' ∈ m.goodSet p₀
  zeros : ∀ x, x ∈ m.thetaZeros p₀ e ↔ x = p ∨ x ∈ Yset
  zeros' : ∀ x, x ∈ m.thetaZeros p₀ e' ↔ x = q ∨ x ∈ Yset
  ord : ∀ x, (x = p ∨ x ∈ Yset) → m.thetaPullbackOrderChain p₀ e x = 1
  ord' : ∀ x, (x = q ∨ x ∈ Yset) → m.thetaPullbackOrderChain p₀ e' x = 1

namespace ThirdData

variable (D : ThirdData m p₀)

open scoped Classical in
/-- The pole set `{p, q} ∪ Y`. -/
def poles : Finset M := insert D.p (insert D.q D.Yset)

theorem mem_poles {x : M} : x ∈ D.poles ↔ x = D.p ∨ x = D.q ∨ x ∈ D.Yset := by
  classical
  simp [poles]

theorem notMem_zeros {x : M} (hx : x ∉ D.poles) :
    x ∉ m.thetaZeros p₀ D.e ∧ x ∉ m.thetaZeros p₀ D.e' := by
  rw [D.mem_poles] at hx
  push_neg at hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases (D.zeros x).1 h with h | h
    · exact hx.1 h
    · exact hx.2.2 h
  · rcases (D.zeros' x).1 h with h | h
    · exact hx.2.1 h
    · exact hx.2.2 h

open scoped Classical in
/-- The orders at a point of the pole set. -/
theorem orders (x : M) :
    m.thetaPullbackOrderChain p₀ D.e x = (if x = D.p ∨ x ∈ D.Yset then 1 else 0 : ℕ) ∧
      m.thetaPullbackOrderChain p₀ D.e' x = (if x = D.q ∨ x ∈ D.Yset then 1 else 0 : ℕ) := by
  constructor
  · split_ifs with h
    · exact D.ord x h
    · exact (thetaPullbackOrderChain_eq_zero_iff D.e x).2 (fun h' => h ((D.zeros x).1 h'))
  · split_ifs with h
    · exact D.ord' x h
    · exact (thetaPullbackOrderChain_eq_zero_iff D.e' x).2 (fun h' => h ((D.zeros' x).1 h'))

open scoped Classical in
/-- **The normalised-by-`2πi` third-kind differential**
`(2πi)⁻¹ d log [θ(ℓ − e)/θ(ℓ − e')]`. -/
def mero : MeroDiff S where
  coeff i z := (2 * π * I)⁻¹ * rawCoeff m p₀ D.e D.e' i z
  poles := D.poles
  holOn := by
    refine ⟨fun i z hz hw => ?_, fun i j z hz _ => ?_⟩
    · have h := D.notMem_zeros hw
      exact analyticAt_const.mul (analyticAt_rawCoeff hz h.1 h.2)
    · rw [rawCoeff_cocycle _ _ hz]
      ring
  res x := if x = D.p then (2 * π * I)⁻¹ else if x = D.q then -(2 * π * I)⁻¹ else 0
  dbl _ := 0
  principal x hx := by
    set i := atlasChartIdx S x
    have hxs : x ∈ (S.chart i).source := mem_atlasChartIdx S x
    have hz : ctr S x ∈ (S.chart i).target := (S.chart i).map_source hxs
    have hsx : (S.chart i).symm (ctr S x) = x := (S.chart i).left_inv hxs
    obtain ⟨ho1, ho2⟩ := D.orders x
    have ho1' : m.thetaPullbackOrderChain p₀ D.e ((S.chart i).symm (ctr S x)) =
        ((if x = D.p ∨ x ∈ D.Yset then 1 else 0 : ℕ) : ℕ∞) := by
      rw [hsx]; exact ho1
    have ho2' : m.thetaPullbackOrderChain p₀ D.e' ((S.chart i).symm (ctr S x)) =
        ((if x = D.q ∨ x ∈ D.Yset then 1 else 0 : ℕ) : ℕ∞) := by
      rw [hsx]; exact ho2
    obtain ⟨G, hG, hev⟩ := rawCoeff_principal hz (by split_ifs <;> omega)
      (by split_ifs <;> omega) ho1' ho2'
    refine ⟨fun w => (2 * π * I)⁻¹ * G w, analyticAt_const.mul hG, ?_⟩
    filter_upwards [hev] with w hw
    rw [hw]
    have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rcases (D.mem_poles).1 hx with rfl | rfl | hxY
    · simp [D.hpq, D.hpY]
      ring
    · simp [D.hpq.symm, D.hqY]
      ring
    · have hp : x ≠ D.p := fun h => D.hpY (h ▸ hxY)
      have hq : x ≠ D.q := fun h => D.hqY (h ▸ hxY)
      simp [hp, hq, hxY]

theorem mero_poles : D.mero.poles = D.poles := rfl

theorem mero_res_p : D.mero.res D.p = (2 * π * I)⁻¹ := by
  simp [mero]

theorem mero_res_q : D.mero.res D.q = -(2 * π * I)⁻¹ := by
  simp [mero, D.hpq.symm]

theorem mero_res_Y {x : M} (hx : x ∈ D.Yset) : D.mero.res x = 0 := by
  have hp : x ≠ D.p := fun h => D.hpY (h ▸ hx)
  have hq : x ≠ D.q := fun h => D.hqY (h ▸ hx)
  simp [mero, hp, hq]

theorem mero_dbl (x : M) : D.mero.dbl x = 0 := rfl

theorem mero_coeff (i : S.ι) (z : ℂ) :
    D.mero.coeff i z = (2 * π * I)⁻¹ * rawCoeff m p₀ D.e D.e' i z := rfl

end ThirdData

end ArithCoh.Theta.Reciprocity
