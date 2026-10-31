import FaltingsTheorem2Final
import FaltingsArakelovAlgebraicMeromorphicCurrent
import FaltingsRRM5ceGreenChartAnalytic
import FaltingsArakelovPrincipalLocal
import FaltingsArakelovPrincipalGreen

/-! # T1-ii on `X_σ`: Green's expansion of `log |f|` and T1-ii for every meromorphic `f`

**(A) Green's expansion** (any smooth area density `A`, `G = G_A`). For a meromorphic function
`f` on `X_σ` with `div f = N` (`XSigmaUnit N`):

* `XSigmaUnit.order_f_eq`: in every chart, the order of `f` at `z` is exactly `N(φ⁻¹ z)` (the
  orders of `f` and `f⁻¹` are `≥ N`, `≥ −N` and add up to `0`);
* `XSigmaUnit.ptVal`: the value of `f` at a point (chart independent, `ptVal_eq`);
* `xSigmaUnit_logLocalForm`: `log |f|` has the local form `N(y) log |z_y − z_y(y)| + H` near every
  `y` (`H` real smooth harmonic: `f = (z − z(y))^{N(y)} g` with `g` holomorphic, `g(y) ≠ 0`,
  `m5ce_logNorm_harmonic_of_chartAnalyticAt`);
* `xSigmaUnit_current`: Poincaré–Lelong `∫ log |f| Δ_F φ dμ_A = −Σ_x N(x) φ(x)`
  (`arakelovLog_current_of_localForm`), and `xSigmaUnit_degree_eq_zero`: `deg div f = 0`
  (test with `φ = 1`);
* `xSigmaUnit_greenWeak`: `h = log |f| − Σ_y N(y) log G_A(y, ·)` is weakly harmonic (with
  `arakelovGreenLogNorm_current` and `deg N = 0`);
* **`xSigmaUnit_greenNorm_up_to_const`**: `|f| = e^k · Π_y G_A(y, ·)^{N(y)}` off `supp N`
  (`arakelovWeakHarmonic_eq_mean`: weakly harmonic ⇒ constant on the compact connected `X_σ`);
* `XSigmaUnit.smul` and **`xSigmaUnit_exists_greenNorm`**: `e^{−k} f` has Green norm
  (`IsGreenNorm`), hence is a Green isometry (`xSigmaUnit_exists_greenIsometry`).

**(B) T1-ii for every `f`** (at `μ_Ar`). `xSigma_T1ii_ratio_const` shows that
`c(N) = ν(E − N)/ν(E)` is one constant, and D03 + Abel (`xSigma_T1ii_nu`) give `c(N) = 1` when
`N = (ΣP − Q) − (ΣP' − Q')` with both general. For an arbitrary principal `N` the divisors `E` and
`E − N` can not both be of the form `ΣP − Q` (as divisors), and `XSigmaJacobiRepresentation`
only relates `E − N` to a general divisor by a *further* function `f'`, whose constant `c(div f')`
is again unknown: the named classical inputs only give `c(N) c(N') = 1`. The minimal extra input
is the classical generation statement

* **`XSigmaPrincipalPairGenerated`** (named Prop): every principal divisor is a finite sum of
  principal divisors `(ΣP − Q) − (ΣP' − Q')` with both general (classically:
  `N = Σ_k (x_k − y_k)`, move a general effective `D_0` of degree `g` along
  `D_k ~ D_{k−1} + x_k − y_k`; `div` of the connecting functions is `(D_k − x_k) − (D_{k−1} − y_k)`),

and then

* `xSigma_T1ii_pair`: T1-ii for one pair-shaped principal divisor (any unit, normalized by (A));
* **`xSigmaT1iiGeneral_of_pairGenerated`**: `XSigmaT1iiGeneral` from Abel and
  `XSigmaPrincipalPairGenerated`.

**Theorem 2**: `XSigmaJacobiRepresentationDiv` (the representation hypothesis without the Green
norm, which is now proved), `xSigmaJacobiRepresentation_of_div`, and
**`faltingsTheorem2_T1iiFinal`**: Theorem 2 at `μ_Ar` from `XSigmaJacobiRepresentationDiv`,
`XSigmaAbelPrincipal` and `XSigmaPrincipalPairGenerated` (no `XSigmaT1iiGeneral`, no `IsGreenNorm`).
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField Filter Set Module MeasureTheory
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open scoped Topology

namespace ArithCoh.Theta.LambdaLine

namespace XSigmaUnit

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance faltingsLambdaT1iiFinalTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable {N : ComplexFibreAnalyticDivisor C σ} (u : XSigmaUnit C σ hSmooth N)

/-- **The order of `f` is exactly `N`** in every chart. -/
theorem order_f_eq (i : I) {z : ℂ} (hz : z ∈ (φ i).target) :
    meromorphicOrderAt (u.f.val i) z = ((N ((φ i).symm z) : ℤ) : WithTop ℤ) := by
  classical
  have h1 := complexFibreRRL_order_ge u.f hz
  have h2 := complexFibreRRL_order_ge u.finv hz
  have hf := complexFibreRRL_meromorphicAt u.f hz
  have hg := complexFibreRRL_meromorphicAt u.finv hz
  have hprod : meromorphicOrderAt (u.f.val i * u.finv.val i) z = 0 := by
    have hev : (u.f.val i * u.finv.val i) =ᶠ[𝓝[≠] z] fun _ => (1 : ℂ) := by
      filter_upwards [complexFibreRR_eventually_ne_not_mem (S := N.support) hz] with w hw
      exact u.mul_inv i w hw.1 (Finsupp.notMem_support_iff.1 hw.2)
    rw [meromorphicOrderAt_congr hev, meromorphicOrderAt_const, if_neg one_ne_zero]
  rw [meromorphicOrderAt_mul hf hg] at hprod
  simp only [Finsupp.neg_apply, neg_neg] at h1
  have hA : meromorphicOrderAt (u.f.val i) z ≠ ⊤ := by
    intro h; rw [h, top_add] at hprod; simp at hprod
  have hB : meromorphicOrderAt (u.finv.val i) z ≠ ⊤ := by
    intro h; rw [h, add_top] at hprod; simp at hprod
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hA
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 hB
  rw [← ha, ← hb] at hprod
  rw [← ha] at h1 ⊢
  rw [← hb] at h2
  have hab : a + b = 0 := by exact_mod_cast hprod
  have h1' : N ((φ i).symm z) ≤ a := by exact_mod_cast h1
  have h2' : -N ((φ i).symm z) ≤ b := by exact_mod_cast h2
  exact congrArg _ (by omega)

/-- The value of `f` at a point (in its canonical chart). -/
def ptVal (q : ComplexRationalPoint C σ) : ℂ :=
  u.f.val (complexFibreCanonicalUnitFrameChart C σ q)
    (φ (complexFibreCanonicalUnitFrameChart C σ q) q)

theorem mem_canonical_source (q : ComplexRationalPoint C σ) :
    q ∈ (φ (complexFibreCanonicalUnitFrameChart C σ q)).source :=
  complexFibreLineFrameChart_mem_source C σ hSmooth O _

/-- The value of `f` at `q` does not depend on the chart. -/
theorem ptVal_eq (i : I) {q : ComplexRationalPoint C σ} (hq : q ∈ (φ i).source) :
    u.f.val i (φ i q) = u.ptVal q := by
  have hmem : φ i q ∈ ((φ i).symm.trans
      (φ (complexFibreCanonicalUnitFrameChart C σ q))).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(φ i).map_source hq, ?_⟩
    rw [Set.mem_preimage, (φ i).left_inv hq]
    exact mem_canonical_source (hSmooth := hSmooth) q
  rw [u.f.property.2.2.1 i _ _ hmem, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    (φ i).left_inv hq]
  rfl

theorem ptVal_ne_zero {q : ComplexRationalPoint C σ} (hq : N q = 0) : u.ptVal q ≠ 0 := by
  have hqs := mem_canonical_source (hSmooth := hSmooth) q
  have hz := (φ (complexFibreCanonicalUnitFrameChart C σ q)).map_source hqs
  have h := u.mul_inv _ _ hz (by
    rw [(φ (complexFibreCanonicalUnitFrameChart C σ q)).left_inv hqs]; exact hq)
  intro h0
  unfold ptVal at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

/-- `log |f|` is continuous off `supp N`. -/
theorem logNorm_continuousAt {q : ComplexRationalPoint C σ} (hq : N q = 0) :
    ContinuousAt (fun p => Real.log ‖u.ptVal p‖) q := by
  set c := complexFibreCanonicalUnitFrameChart C σ q
  have hqs : q ∈ (φ c).source := mem_canonical_source (hSmooth := hSmooth) q
  have hz : φ c q ∈ (φ c).target := (φ c).map_source hqs
  have hana : AnalyticAt ℂ (u.f.val c) (φ c q) :=
    u.f.property.1 c _ hz (by rw [Finsupp.neg_apply, (φ c).left_inv hqs, hq, neg_zero])
  have hcont : ContinuousAt (fun p => u.f.val c (φ c p)) q :=
    hana.continuousAt.comp ((φ c).continuousAt hqs)
  have hev : (fun p => u.f.val c (φ c p)) =ᶠ[𝓝 q] u.ptVal := by
    filter_upwards [(φ c).open_source.mem_nhds hqs] with p hp
    exact u.ptVal_eq c hp
  have hne : u.f.val c (φ c q) ≠ 0 := by rw [u.ptVal_eq c hqs]; exact u.ptVal_ne_zero hq
  exact ((hcont.norm.log (norm_ne_zero_iff.2 hne)).congr
    (hev.fun_comp fun x => Real.log ‖x‖))

/-- **Rescaling** `f ↦ a f`. -/
def smul (a : ℂ) (ha : a ≠ 0) : XSigmaUnit C σ hSmooth N where
  f := a • u.f
  finv := a⁻¹ • u.finv
  mul_inv i z hz h0 := by
    change (a * u.f.val i z) * (a⁻¹ * u.finv.val i z) = 1
    rw [mul_mul_mul_comm, mul_inv_cancel₀ ha, one_mul, u.mul_inv i z hz h0]

theorem smul_f_val (a : ℂ) (ha : a ≠ 0) (i : I) (z : ℂ) :
    (u.smul a ha).f.val i z = a * u.f.val i z := rfl

end XSigmaUnit

end ArithCoh.Theta.LambdaLine

namespace ArithCoh.Faltings.Noether

open ArithCoh.Faltings.RiemannRochConstruction

local instance faltingsLambdaT1iiFinalTopology' {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsLambdaT1iiFinalMeasurableSpace {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance faltingsLambdaT1iiFinalBorelSpace {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

section GreenExpansion

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A

/-- **The local form of `log |f|`**: near every `y`, `log |f| = N(y) log |z_y − z_y(y)| + H` with
`H` real, smooth and harmonic. -/
theorem xSigmaUnit_logLocalForm {N : ComplexFibreAnalyticDivisor C σ}
    (u : XSigmaUnit C σ hSmooth N) :
    RR.ArakelovLogLocalForm C σ hSmooth A (fun q => Real.log ‖u.ptVal q‖) N := by
  classical
  intro y
  set c := complexFibreCanonicalUnitFrameChart C σ y with hc
  have hys : y ∈ (φ c).source := complexFibreLineFrameChart_mem_source C σ hSmooth O c
  set z₀ := φ c y with hz₀
  have hz : z₀ ∈ (φ c).target := (φ c).map_source hys
  have hzy : (φ c).symm z₀ = y := (φ c).left_inv hys
  have hord := u.order_f_eq c hz
  rw [hzy] at hord
  obtain ⟨g, hg, hg0, hfg⟩ :=
    (meromorphicOrderAt_eq_int_iff (complexFibreRRL_meromorphicAt u.f hz)).1 hord
  have hΦ : Tendsto (φ c) (𝓝 y) (𝓝 z₀) := (φ c).continuousAt hys
  have E1 : ∀ᶠ q in 𝓝 y, φ c q ≠ z₀ →
      u.f.val c (φ c q) = (φ c q - z₀) ^ (N y) • g (φ c q) :=
    hΦ.eventually (eventually_nhdsWithin_iff.1 hfg)
  have E2 : ∀ᶠ q in 𝓝 y, g (φ c q) ≠ 0 := hΦ.eventually (hg.continuousAt.eventually_ne hg0)
  have E3 : ∀ᶠ q in 𝓝 y, q ∈ (φ c).source := (φ c).open_source.mem_nhds hys
  have E4 : ∀ᶠ q in 𝓝 y, q ∉ ((N.support.erase y : Finset _) : Set (ComplexRationalPoint C σ)) := by
    haveI : T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ
    exact ((N.support.erase y).finite_toSet.isClosed.isOpen_compl).mem_nhds
      (by simp)
  obtain ⟨S, hSP, hSo, hyS⟩ := eventually_nhds_iff.1 (E1.and (E2.and (E3.and E4)))
  have hF : RR.M5ceChartAnalyticAt C σ hSmooth y fun q => g (φ c q) :=
    ⟨g, hg, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨H, W, hWo, hyW, hWS, hWs, hHre, hHval, hLF⟩ :=
    RR.m5ce_logNorm_harmonic_of_chartAnalyticAt A hF hg0 S hSo hyS
  refine ⟨W, hWo, hyW, hWs, fun x hx hxW => ?_, H, hHre, hLF, fun q hqW hqy => ?_⟩
  · by_contra hxy
    exact (hSP x (hWS hxW)).2.2.2 (by simp [hxy, Finsupp.mem_support_iff.1 hx])
  · obtain ⟨h1, h2, h3, -⟩ := hSP q (hWS hqW)
    have hne : φ c q ≠ z₀ := fun h => hqy ((φ c).injOn h3 hys h)
    have hval : u.ptVal q = (φ c q - z₀) ^ (N y) * g (φ c q) := by
      rw [← u.ptVal_eq c h3, h1 hne, smul_eq_mul]
    change Real.log ‖u.ptVal q‖ = (N y : ℝ) * Real.log ‖φ c q - z₀‖ + (H.val q).re
    rw [hHval q hqW, hval, norm_mul, norm_zpow,
      Real.log_mul (zpow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)))
        (norm_ne_zero_iff.2 h2), Real.log_zpow]

/-- **Poincaré–Lelong for `f`**: `log |f| ∈ L¹` and `∫ log |f| Δ_F φ dμ = −Σ_x N(x) φ(x)`. -/
theorem xSigmaUnit_current {N : ComplexFibreAnalyticDivisor C σ}
    (u : XSigmaUnit C σ hSmooth N) :
    Integrable (fun q => Real.log ‖u.ptVal q‖) μ ∧
      ∀ ψ : complexFibreSmoothScalarSubmodule C σ hSmooth,
        Integrable (fun q => ((Real.log ‖u.ptVal q‖ : ℝ) : ℂ) * (LF ψ).val q) μ ∧
        (∫ q, ((Real.log ‖u.ptVal q‖ : ℝ) : ℂ) * (LF ψ).val q ∂μ) =
          -(N.sum fun x n => (n : ℂ) * ψ.val x) :=
  RR.arakelovLog_current_of_localForm C σ hSmooth P A _ N (xSigmaUnit_logLocalForm C σ hSmooth A u)

include P A in
/-- **`deg div f = 0`** (test the current of `log |f|` against `1`). -/
theorem xSigmaUnit_degree_eq_zero {N : ComplexFibreAnalyticDivisor C σ}
    (u : XSigmaUnit C σ hSmooth N) : arakelovDivisorDegree N = 0 := by
  have h := ((xSigmaUnit_current C σ hSmooth P A u).2
    (complexFibreSmoothScalarConstant C σ hSmooth 1)).2
  rw [complexFibreSmoothScalarFaltingsLaplacian_constant] at h
  have h0 : (fun q => ((Real.log ‖u.ptVal q‖ : ℝ) : ℂ) *
      (0 : complexFibreSmoothScalarSubmodule C σ hSmooth).val q) = fun _ => 0 := by
    funext q; exact mul_zero _
  rw [h0, integral_zero] at h
  have h1 : (N.sum fun x n => (n : ℂ) * (complexFibreSmoothScalarConstant C σ hSmooth 1).val x) =
      ((arakelovDivisorDegree N : ℝ) : ℂ) := by
    unfold arakelovDivisorDegree Finsupp.sum
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    change (N x : ℂ) * 1 = _
    rw [mul_one]
  rw [h1] at h
  exact_mod_cast (neg_eq_zero.1 h.symm)

/-- `h = log |f| − Σ_y N(y) log G(y, ·)`. -/
def xSigmaUnitGreenDefect {N : ComplexFibreAnalyticDivisor C σ} (u : XSigmaUnit C σ hSmooth N)
    (q : ComplexRationalPoint C σ) : ℝ :=
  Real.log ‖u.ptVal q‖ - arakelovGreenLogNorm C σ hSmooth P A hConnected N q

/-- **`h` is weakly harmonic.** -/
theorem xSigmaUnit_greenWeak {N : ComplexFibreAnalyticDivisor C σ}
    (u : XSigmaUnit C σ hSmooth N) (ψ : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ∫ q, ((xSigmaUnitGreenDefect C σ hSmooth P A hConnected u q : ℝ) : ℂ) * (LF ψ).val q ∂μ =
      0 := by
  obtain ⟨hi1, he1⟩ := (xSigmaUnit_current C σ hSmooth P A u).2 ψ
  obtain ⟨hi2, he2⟩ := arakelovGreenLogNorm_current C σ hSmooth P A hConnected N ψ
  have hfun : (fun q => ((xSigmaUnitGreenDefect C σ hSmooth P A hConnected u q : ℝ) : ℂ) *
      (LF ψ).val q) = fun q => ((Real.log ‖u.ptVal q‖ : ℝ) : ℂ) * (LF ψ).val q -
        ((arakelovGreenLogNorm C σ hSmooth P A hConnected N q : ℝ) : ℂ) * (LF ψ).val q := by
    funext q
    unfold xSigmaUnitGreenDefect
    push_cast
    ring
  rw [hfun, integral_sub hi1 hi2, he1, he2, xSigmaUnit_degree_eq_zero C σ hSmooth P A u, zero_div,
    Complex.ofReal_zero, zero_mul, add_zero, sub_self]

include hConnected in
theorem xSigmaUnit_greenDefect_continuousOn {N : ComplexFibreAnalyticDivisor C σ}
    (u : XSigmaUnit C σ hSmooth N) :
    ContinuousOn (xSigmaUnitGreenDefect C σ hSmooth P A hConnected u)
      ((N.support : Set (ComplexRationalPoint C σ))ᶜ) := by
  intro q hq
  have hq0 : N q = 0 := Finsupp.notMem_support_iff.1 hq
  refine ContinuousAt.continuousWithinAt ?_
  refine (u.logNorm_continuousAt hq0).sub ?_
  have hfun : arakelovGreenLogNorm C σ hSmooth P A hConnected N =
      fun p => ∑ x ∈ N.support, (N x : ℝ) * Real.log (GA x p) := by
    funext p; rfl
  rw [hfun]
  refine tendsto_finset_sum _ fun x hx => ?_
  have hxq : q ≠ x := fun h => hq (h ▸ hx)
  exact continuousAt_const.mul
    ((complexFibreMultiplicativeGreen_continuous C σ hSmooth P A hConnected x).continuousAt.log
      (complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected x q hxq).ne')

/-- `exp (Σ_y N(y) log G(y, q)) = Π_y G(y, q)^{N(y)}` off `supp N`. -/
theorem exp_greenLogNorm {N : ComplexFibreAnalyticDivisor C σ} {q : ComplexRationalPoint C σ}
    (hq : N q = 0) :
    Real.exp (arakelovGreenLogNorm C σ hSmooth P A hConnected N q) =
      ∏ y ∈ N.support, GA y q ^ (N y) := by
  unfold arakelovGreenLogNorm Finsupp.sum
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun y hy => ?_
  have hqy : q ≠ y := fun h => Finsupp.mem_support_iff.1 hy (h ▸ hq)
  have hpos := complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected y q hqy
  show Real.exp ((N y : ℝ) * Real.log (GA y q)) = _
  rw [mul_comm, ← Real.rpow_def_of_pos hpos, Real.rpow_intCast]

/-- **Green's expansion of `log |f|`** (A): `|f| = e^k · Π_y G_A(y, ·)^{N(y)}` off `supp N`. -/
theorem xSigmaUnit_greenNorm_up_to_const {N : ComplexFibreAnalyticDivisor C σ}
    (u : XSigmaUnit C σ hSmooth N) :
    ∃ k : ℝ, ∀ (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ), z ∈ (φ i).target →
      N ((φ i).symm z) = 0 →
        ‖u.f.val i z‖ = Real.exp k * ∏ y ∈ N.support, GA y ((φ i).symm z) ^ (N y) := by
  obtain ⟨hi1, -⟩ := xSigmaUnit_current C σ hSmooth P A u
  have hint : Integrable (xSigmaUnitGreenDefect C σ hSmooth P A hConnected u) μ :=
    hi1.sub (RR.arakelovGreenLogNorm_integrable_and_integral C σ hSmooth P A hConnected N).1
  refine ⟨(Measure.real μ univ)⁻¹ * ∫ q, xSigmaUnitGreenDefect C σ hSmooth P A hConnected u q ∂μ,
    fun i z hz hN => ?_⟩
  set q := (φ i).symm z
  have hq : N q ∉ ({0}ᶜ : Set ℤ) := by simpa using hN
  have hqs : q ∉ (N.support : Set (ComplexRationalPoint C σ)) := by simpa using hN
  have hk := RR.arakelovWeakHarmonic_eq_mean C σ hSmooth P A hConnected
    (xSigmaUnitGreenDefect C σ hSmooth P A hConnected u) N.support hint
    (xSigmaUnit_greenDefect_continuousOn C σ hSmooth P A hConnected u)
    (xSigmaUnit_greenWeak C σ hSmooth P A hConnected u) q hqs
  have hval : u.f.val i z = u.ptVal q := by
    have h := u.ptVal_eq i ((φ i).map_target hz)
    rwa [(φ i).right_inv hz] at h
  have hpos : 0 < ‖u.ptVal q‖ := norm_pos_iff.2 (u.ptVal_ne_zero hN)
  rw [hval, ← hk, ← exp_greenLogNorm C σ hSmooth P A hConnected hN, ← Real.exp_add]
  unfold xSigmaUnitGreenDefect
  rw [sub_add_cancel, Real.exp_log hpos]

/-- **(A) Every meromorphic `f` has, after rescaling, the Green norm** `|f| = Π_y G_A(y, ·)^{N(y)}`. -/
theorem xSigmaUnit_exists_greenNorm {N : ComplexFibreAnalyticDivisor C σ}
    (u : XSigmaUnit C σ hSmooth N) :
    ∃ (a : ℂ) (ha : a ≠ 0), (u.smul a ha).IsGreenNorm (GA) := by
  obtain ⟨k, hk⟩ := xSigmaUnit_greenNorm_up_to_const C σ hSmooth P A hConnected u
  have ha : ((Real.exp (-k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine ⟨_, ha, fun i z hz hN => ?_⟩
  rw [XSigmaUnit.smul_f_val, norm_mul, hk i z hz hN, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul]

/-- Hence every meromorphic `f`, rescaled, is a Green isometry. -/
theorem xSigmaUnit_exists_greenIsometry {N : ComplexFibreAnalyticDivisor C σ}
    (u : XSigmaUnit C σ hSmooth N) :
    ∃ (a : ℂ) (ha : a ≠ 0), (u.smul a ha).IsGreenIsometry (GA) := by
  obtain ⟨a, ha, h⟩ := xSigmaUnit_exists_greenNorm C σ hSmooth P A hConnected u
  exact ⟨a, ha, xSigmaUnit_isGreenIsometry_of_greenNorm C σ hSmooth P A hConnected _ h⟩

end GreenExpansion

section MuAr

open ArithCoh.RelativeCanonical ArithCoh.Faltings.Theorem2

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]
  [Nonempty (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S₀" => complexFibrePartitionHolAtlas C.toProjectiveFlatRelativeCurve σ hSmooth P
local notation "μAr" => arakelovMuAr C σ hSmooth hGI hg
local notation "GAr" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "dAr" => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "θN" p₀ => xSigmaThetaNormPic C.toProjectiveFlatRelativeCurve σ hSmooth P hConnected
  (xSigmaMarkingD_riemannClassical C σ hSmooth P hg hConnected p₀)

/-- The principal divisors of the pair shape `(ΣP − Q) − (ΣP' − Q')`, both in general position. -/
def XSigmaPairPrincipal (p₀ : ComplexRationalPoint C₀ σ) : Set (ComplexFibreAnalyticDivisor C₀ σ) :=
  {M | Nonempty (XSigmaUnit C₀ σ hSmooth M) ∧
    ∃ (Pt Pt' : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) (Q Q' : ComplexRationalPoint C₀ σ),
      FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
          (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q ∧
        FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
          (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt' Q' ∧
        (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) -
          (∑ j, Finsupp.single (Pt' j) 1 - Finsupp.single Q' 1) = M}

/-- **Principal divisors are generated by pair-shaped ones** (named classical Prop): the divisor of
every meromorphic function on `X_σ` is a finite sum of principal divisors
`(ΣP − Q) − (ΣP' − Q')` with both divisors in general position. -/
def XSigmaPrincipalPairGenerated (p₀ : ComplexRationalPoint C₀ σ) : Prop :=
  ∀ N : ComplexFibreAnalyticDivisor C₀ σ, XSigmaUnit C₀ σ hSmooth N →
    N ∈ AddSubmonoid.closure (XSigmaPairPrincipal C σ hSmooth P hGI hg hConnected p₀)

/-- The invariance `E ↦ E − N` (`L = Ω = 0` is preserved and `ν` is unchanged). -/
def XSigmaNuShiftInvariant (ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ)
    (N : ComplexFibreAnalyticDivisor C₀ σ) : Prop :=
  ∀ E : ComplexFibreAnalyticDivisor C₀ σ,
    finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth E) = 0 →
    finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth E) = 0 →
      finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth (E - N)) = 0 ∧
      finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth (E - N)) = 0 ∧ ν (E - N) = ν E

/-- **T1-ii for one pair-shaped principal divisor** (any `f`, normalized by (A)). -/
theorem xSigma_T1ii_pair (p₀ : ComplexRationalPoint C₀ σ)
    (hAbel : XSigmaAbelPrincipal C σ hSmooth P hg hConnected p₀)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    {M : ComplexFibreAnalyticDivisor C₀ σ}
    (hM : M ∈ XSigmaPairPrincipal C σ hSmooth P hGI hg hConnected p₀) :
    XSigmaNuShiftInvariant C σ hSmooth ν M := by
  obtain ⟨⟨u⟩, Pt, Pt', Q, Q', hgen, hgen', hN⟩ := hM
  obtain ⟨a, ha, hiso⟩ := xSigmaUnit_exists_greenIsometry C₀ σ hSmooth P μAr hConnected u
  intro E hL hΩ
  refine ⟨?_, ?_, ?_⟩
  · rw [← ((u.smul a ha).mL E (E - M) (sub_sub_cancel E M)).finrank_eq, hL]
  · rw [← ((u.smul a ha).mΩ E (E - M) (sub_sub_cancel E M)).finrank_eq, hΩ]
  · exact xSigma_T1ii_nu C σ hSmooth P hGI hg hConnected p₀ hAbel hν (u.smul a ha) hiso Pt Pt' Q Q'
      hgen hgen' hN E hL hΩ

/-- **(B) T1-ii for every meromorphic `f`**: `XSigmaT1iiGeneral` from Abel's theorem and the
generation of principal divisors by pair-shaped ones. -/
theorem xSigmaT1iiGeneral_of_pairGenerated (p₀ : ComplexRationalPoint C₀ σ)
    (hAbel : XSigmaAbelPrincipal C σ hSmooth P hg hConnected p₀)
    (hgen : XSigmaPrincipalPairGenerated C σ hSmooth P hGI hg hConnected p₀) :
    XSigmaT1iiGeneral C σ hSmooth P hGI hg hConnected := by
  intro N u hu ν hν E hL hΩ
  have hmem := hgen N u
  clear hu u
  have key : XSigmaNuShiftInvariant C σ hSmooth ν N := by
    induction hmem using AddSubmonoid.closure_induction with
    | mem M hM => exact xSigma_T1ii_pair C σ hSmooth P hGI hg hConnected p₀ hAbel hν hM
    | zero => intro E hL hΩ; rw [sub_zero]; exact ⟨hL, hΩ, rfl⟩
    | add N₁ N₂ _ _ h₁ h₂ =>
      intro E hL hΩ
      obtain ⟨hL₁, hΩ₁, hν₁⟩ := h₁ E hL hΩ
      obtain ⟨hL₂, hΩ₂, hν₂⟩ := h₂ (E - N₁) hL₁ hΩ₁
      rw [sub_add_eq_sub_sub]
      exact ⟨hL₂, hΩ₂, hν₂.trans hν₁⟩
  exact (key E hL hΩ).2.2

/-- **Jacobi inversion for divisors without cohomology, divisor level** (named classical Prop):
every `E` with `L(E) = Ω(E) = 0` is `E − div f = ΣP' − Q` in general position for a meromorphic
`f` (no Green norm required: it is proved, `xSigmaUnit_exists_greenNorm`). -/
def XSigmaJacobiRepresentationDiv (p₀ : ComplexRationalPoint C₀ σ) : Prop :=
  ∀ E : ComplexFibreAnalyticDivisor C₀ σ,
    finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth E) = 0 →
    finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth E) = 0 →
    ∃ (N : ComplexFibreAnalyticDivisor C₀ σ) (_ : XSigmaUnit C₀ σ hSmooth N)
      (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) (Q : ComplexRationalPoint C₀ σ),
        FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
          (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q ∧
        E - N = ∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1

omit [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)] in
/-- The representation with Green norm follows from the divisor-level one by (A). -/
theorem xSigmaJacobiRepresentation_of_div (p₀ : ComplexRationalPoint C₀ σ)
    (hrep : XSigmaJacobiRepresentationDiv C σ hSmooth P hGI hg hConnected p₀) :
    XSigmaJacobiRepresentation C σ hSmooth P hGI hg hConnected p₀ := by
  intro E hL hΩ
  obtain ⟨N, u, Pt, Q, hgen, hE⟩ := hrep E hL hΩ
  obtain ⟨a, ha, hn⟩ := xSigmaUnit_exists_greenNorm C₀ σ hSmooth P μAr hConnected u
  exact ⟨N, u.smul a ha, hn, Pt, Q, hgen, hE⟩

local notation "μ" => complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P (arakelovMuAr C σ hSmooth hGI hg)

/-- **Faltings' Theorem 2 on `X_σ` at `G_{μ_Ar}`** (p. 398), with Theorem 1 (ii) proved for every
meromorphic `f`: for every Theorem-1 system `ν` and `ε > 0` there is `d₀` such that for every
divisor `D` with `deg D ≥ d₀` and `Ω(D) = 0` and every `L²(μ_Ar)`-orthonormal basis `b` of
`Γ(X_σ, O(D))`, `Vol{f : ∫ ‖f‖² dμ_Ar ≤ 1} ≥ exp(−ε (deg D)²)`. Named classical inputs:
Jacobi inversion at divisor level (`XSigmaJacobiRepresentationDiv`), Abel's theorem
(`XSigmaAbelPrincipal`) and the generation of principal divisors by pair-shaped ones
(`XSigmaPrincipalPairGenerated`); Green's expansion of `log |f|` is proved. -/
theorem faltingsTheorem2_T1iiFinal (p₀ : ComplexRationalPoint C₀ σ)
    (hrep : XSigmaJacobiRepresentationDiv C σ hSmooth P hGI hg hConnected p₀)
    (hAbel : XSigmaAbelPrincipal C σ hSmooth P hg hConnected p₀)
    (hpair : XSigmaPrincipalPairGenerated C σ hSmooth P hGI hg hConnected p₀)
    (ε : ℝ) (hε : 0 < ε) {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν) :
    ∃ d₀ : ℕ, ∀ (D : ComplexFibreAnalyticDivisor C₀ σ),
      (d₀ : ℤ) ≤ complexFibreAnalyticDivisorDeg D →
      ∀ (hΩ : finrank ℂ ((dAr).Ω D) = 0) {r : ℕ} (b : Basis (Fin r) ℂ ((dAr).L D))
        (hmem : ∀ j, MemLp (xSigmaUnitary C₀ σ hSmooth P (μAr) hConnected D (b j).val) 2 (μ))
        (hON : FaltingsT2Orthonormal (μ)
          fun j => xSigmaUnitary C₀ σ hSmooth P (μAr) hConnected D (b j).val),
        Real.exp (-(ε * (complexFibreAnalyticDivisorDeg D : ℝ) ^ 2)) ≤
          faltingsT2Volume (μ) (GAr)
            (xSigmaT2Data C₀ σ hSmooth P (μAr) hConnected ν hν D hΩ b hmem hON) :=
  faltingsTheorem2_final C σ hSmooth P hGI hg hConnected p₀
    (xSigmaJacobiRepresentation_of_div C σ hSmooth P hGI hg hConnected p₀ hrep)
    (xSigmaT1iiGeneral_of_pairGenerated C σ hSmooth P hGI hg hConnected p₀ hAbel hpair) ε hε hν

end MuAr

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.Noether.xSigmaUnit_greenNorm_up_to_const
#print axioms ArithCoh.Faltings.Noether.xSigmaUnit_exists_greenNorm
#print axioms ArithCoh.Faltings.Noether.xSigmaUnit_exists_greenIsometry
#print axioms ArithCoh.Faltings.Noether.xSigmaUnit_degree_eq_zero
#print axioms ArithCoh.Faltings.Noether.xSigmaT1iiGeneral_of_pairGenerated
#print axioms ArithCoh.Faltings.Noether.xSigmaJacobiRepresentation_of_div
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem2_T1iiFinal
