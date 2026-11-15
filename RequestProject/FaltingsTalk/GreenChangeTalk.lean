import RequestProject.FaltingsTalk.GreenChange

/-! # Faltings talk §2, M1(c): consequences, and the talk's rule as written

From `normalizedLogPotential_change` (`c := ∫φ μ + ∫φ ν`):
* `logRegularPart_change`: the smooth regular part `R_A(x, ·)` changes the same way, so the
  regularized diagonal `Re R_A(x, x)` (`= log ‖dz_x‖` of the residue metric) changes by
  `−2 φ(x) + Re c`;
* `logGreen_change`: `log G_{A'} = log G_A + φ(x) + φ(y) − Re c` off the diagonal;
* `pointPairSum_change`: double sums over lists of points (the shape of the repo's
  archimedean point intersection `actualRRPrimeGreenIntersection`);
* `archSelf_degreeZero_invariant`: the archimedean self-intersection of a degree-0 divisor
  of points of `X_σ` is unchanged;
* `talkGreenRule_forces_equal_density`: the talk's rule as written
  (`g_ν = g_μ + φ(x) + φ(y) − ∫φμ` with the talk's own `g = Re u`) forces `ν = μ`;
* `talk_logGreen_of_normalized`: read for `log G` and with `∫φν = 0`, the talk's rule holds.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance greenTalkTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance greenTalkMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance greenTalkBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

include hSmooth in
/-- Points of `X_σ` are not isolated. -/
theorem pointNhdsNE_neBot (p : ComplexRationalPoint C σ) : (𝓝[≠] p).NeBot := by
  let φ := complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p)
  have hp : p ∈ φ.source :=
    complexFibreLineFrameChart_mem_source C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p)
  have ht : φ p ∈ φ.target := φ.map_source hp
  have hsymm : Tendsto φ.symm (𝓝[≠] (φ p)) (𝓝[≠] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc := (φ.continuousAt_symm ht).tendsto
      rw [φ.left_inv hp] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (φ.open_target.mem_nhds ht), self_mem_nhdsWithin]
        with z hz hzp
      intro heq
      apply hzp
      change z = φ p
      rw [← φ.right_inv hz]
      exact congrArg φ heq
  exact hsymm.neBot

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A A' : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "u" => complexFibreNormalizedLogPotential C σ hSmooth P A hConnected
local notation "u'" => complexFibreNormalizedLogPotential C σ hSmooth P A' hConnected
local notation "R" => complexFibreLogRegularPart C σ hSmooth P A hConnected
local notation "R'" => complexFibreLogRegularPart C σ hSmooth P A' hConnected
local notation "G" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
local notation "G'" => complexFibreMultiplicativeGreen C σ hSmooth P A' hConnected
local notation "V" => Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ
local notation "V'" => Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A') univ

variable (φ : complexFibreSmoothScalarSubmodule C σ hSmooth)

/-- The constant of the change of density, `∫ φ μ + ∫ φ ν`. -/
def talkConst : ℂ := meanAgainst C σ hSmooth P A φ.val + meanAgainst C σ hSmooth P A' φ.val

local notation "cst" => talkConst C σ hSmooth P A A' φ

variable (hφ : DensityPoisson C σ hSmooth P A A' φ)
include hφ

theorem logRegularPart_change (q p : ComplexRationalPoint C σ) :
    (R' q).val p = (R q).val p - φ.val p - φ.val q + cst := by
  have h := normalizedLogPotential_change C σ hSmooth P A A' hConnected φ hφ q p
  unfold complexFibreNormalizedLogPotential at h
  unfold talkConst
  linear_combination h

theorem re_normalizedLogPotential_change (q p : ComplexRationalPoint C σ) :
    (u' q p).re = (u q p).re - (φ.val p).re - (φ.val q).re + (cst).re := by
  rw [normalizedLogPotential_change C σ hSmooth P A A' hConnected φ hφ q p]
  simp only [talkConst, Complex.add_re, Complex.sub_re]

/-- **Multiplicative form**: `log G_{A'}(x,y) = log G_A(x,y) + φ(x) + φ(y) − Re(∫φμ + ∫φν)`. -/
theorem logGreen_change (q p : ComplexRationalPoint C σ) (hpq : p ≠ q) :
    Real.log (G' q p) = Real.log (G q p) + (φ.val p).re + (φ.val q).re - (cst).re := by
  rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A' hConnected q p hpq,
    complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected q p hpq,
    Real.log_exp, Real.log_exp, re_normalizedLogPotential_change C σ hSmooth P A A' hConnected φ hφ]
  ring

/-- Double sums over lists of points (the repo's archimedean point-intersection shape). -/
theorem pointPairSum_change (L T : List (ComplexRationalPoint C σ)) :
    (L.map fun x => (T.map fun y => (u' x y).re).sum).sum =
      (L.map fun x => (T.map fun y => (u x y).re).sum).sum -
        T.length * (L.map fun x => (φ.val x).re).sum -
        L.length * (T.map fun y => (φ.val y).re).sum + L.length * T.length * (cst).re := by
  have hin : ∀ x, (T.map fun y => (u' x y).re).sum = (T.map fun y => (u x y).re).sum -
      T.length * (φ.val x).re - (T.map fun y => (φ.val y).re).sum + T.length * (cst).re := by
    intro x
    induction T with
    | nil => simp
    | cons y T ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih, re_normalizedLogPotential_change C σ hSmooth P A A' hConnected φ hφ x y]
      push_cast; ring
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [hin x, ih]
    push_cast; ring
omit hφ

/-- The archimedean local pairing kernel: `Re u_A(x, y)` off the diagonal and the
regularized diagonal `Re R_A(x, x)` (`= log ‖dz_x‖`, adjunction) on it. -/
def archKernel (B : ComplexFibreSmoothAreaDensity C σ hSmooth O) (x y : ComplexRationalPoint C σ) : ℝ := by
  classical
  exact if x = y then ((complexFibreLogRegularPart C σ hSmooth P B hConnected x).val x).re
    else (complexFibreNormalizedLogPotential C σ hSmooth P B hConnected x y).re

/-- The archimedean self-intersection of a divisor of points of `X_σ`. -/
def archSelf (B : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (D : ComplexRationalPoint C σ →₀ ℤ) : ℝ :=
  ∑ x ∈ D.support, ∑ y ∈ D.support, (D x : ℝ) * D y * archKernel C σ hSmooth P hConnected B x y

include hφ in
theorem archKernel_change (x y : ComplexRationalPoint C σ) :
    archKernel C σ hSmooth P hConnected A' x y = archKernel C σ hSmooth P hConnected A x y -
      (φ.val x).re - (φ.val y).re + (cst).re := by
  unfold archKernel
  split_ifs with h
  · subst h
    rw [logRegularPart_change C σ hSmooth P A A' hConnected φ hφ]
    simp only [Complex.add_re, Complex.sub_re]
  · rw [re_normalizedLogPotential_change C σ hSmooth P A A' hConnected φ hφ]
    ring

include hφ in
/-- **Degree-0 invariance**: `O(D)²` (archimedean part) does not change. -/
theorem archSelf_degreeZero_invariant (D : ComplexRationalPoint C σ →₀ ℤ)
    (hD : ∑ x ∈ D.support, (D x : ℝ) = 0) :
    archSelf C σ hSmooth P hConnected A' D = archSelf C σ hSmooth P hConnected A D := by
  unfold archSelf
  simp_rw [archKernel_change C σ hSmooth P A A' hConnected φ hφ, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hl : ∀ a : ComplexRationalPoint C σ → ℝ,
      ∑ x ∈ D.support, ∑ y ∈ D.support, (D x : ℝ) * D y * a x = 0 := by
    intro a
    have : ∀ x, ∑ y ∈ D.support, (D x : ℝ) * D y * a x = (D x * a x) * ∑ y ∈ D.support, (D y : ℝ) :=
      fun x => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    simp_rw [this, hD, mul_zero, Finset.sum_const_zero]
  have hr : ∀ a : ComplexRationalPoint C σ → ℝ,
      ∑ x ∈ D.support, ∑ y ∈ D.support, (D x : ℝ) * D y * a y = 0 := by
    intro a
    have : ∀ x, ∑ y ∈ D.support, (D x : ℝ) * D y * a y = (D x : ℝ) * ∑ y ∈ D.support, D y * a y :=
      fun x => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    simp_rw [this]
    rw [← Finset.sum_mul, hD, zero_mul]
  have h1 := hl fun x => (φ.val x).re
  have h2 := hr fun y => (φ.val y).re
  have h3 := hl fun _ => (cst).re
  simp only at h1 h2 h3
  rw [h1, h2, h3]; ring

/-- The talk's variation rule *as written*, with the talk's own `g_μ = Re u_A`. -/
def TalkGreenRule : Prop :=
  ∀ x y : ComplexRationalPoint C σ, x ≠ y →
    (u' x y).re = (u x y).re + (φ.val x).re + (φ.val y).re -
      (meanAgainst C σ hSmooth P A φ.val).re

include hφ in
/-- **The talk's rule as written is false unless `ν = μ`**: if it holds, then
`dμ_{A'}/dμ_A = V'/V` everywhere, i.e. the probability measures coincide. -/
theorem talkGreenRule_forces_equal_density (hT : TalkGreenRule C σ hSmooth P A A' hConnected φ) :
    ∀ p, densityRatio C σ hSmooth A A' p = V' / V := by
  set κ := (cst).re + (meanAgainst C σ hSmooth P A φ.val).re
  have hpair : ∀ x y, x ≠ y → 2 * ((φ.val x).re + (φ.val y).re) = κ := by
    intro x y hxy
    have h1 := hT x y hxy
    rw [re_normalizedLogPotential_change C σ hSmooth P A A' hConnected φ hφ] at h1
    linarith
  have hcont : Continuous fun y => (φ.val y).re :=
    Complex.continuous_re.comp (complexFibreSmoothScalar_continuous C σ hSmooth φ)
  have hconst : ∀ x, (φ.val x).re = κ / 4 := by
    intro x
    haveI := pointNhdsNE_neBot C σ hSmooth x
    have ht : Tendsto (fun y => 2 * ((φ.val x).re + (φ.val y).re)) (𝓝[≠] x)
        (𝓝 (2 * ((φ.val x).re + (φ.val x).re))) :=
      ((continuous_const.mul (continuous_const.add hcont)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have he : (fun y => 2 * ((φ.val x).re + (φ.val y).re)) =ᶠ[𝓝[≠] x] fun _ => κ := by
      filter_upwards [self_mem_nhdsWithin] with y hy using hpair x y (Ne.symm hy)
    have := tendsto_nhds_unique (ht.congr' he) tendsto_const_nhds
    linarith
  have hφc : φ = complexFibreSmoothScalarConstant C σ hSmooth ((κ / 4 : ℝ) : ℂ) := by
    apply Subtype.ext; funext x
    apply Complex.ext
    · change (φ.val x).re = (((κ / 4 : ℝ) : ℂ)).re
      rw [Complex.ofReal_re]; exact hconst x
    · change (φ.val x).im = (((κ / 4 : ℝ) : ℂ)).im
      rw [Complex.ofReal_im]; exact hφ.real x
  intro p
  have h := hφ.eq p
  rw [hφc, complexFibreSmoothScalarFaltingsLaplacian_constant] at h
  have h0 : (densityRatio C σ hSmooth A A' p / V' - V⁻¹ : ℝ) = 0 := by
    have h' : ((densityRatio C σ hSmooth A A' p / V' - V⁻¹ : ℝ) : ℂ) = 0 := h.symm
    exact_mod_cast h'
  have hV : V ≠ 0 := complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A p
  have hV' : V' ≠ 0 := complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A' p
  field_simp at h0 ⊢
  linarith

include hφ in
/-- **The talk's rule, corrected reading**: for `log G` (= `−g`) and `φ` normalized by
`∫ φ ν = 0`, `log G_{A'}(x,y) = log G_A(x,y) + φ(x) + φ(y) − ∫ φ μ`. -/
theorem talk_logGreen_of_normalized (hn : meanAgainst C σ hSmooth P A' φ.val = 0)
    (q p : ComplexRationalPoint C σ) (hpq : p ≠ q) :
    Real.log (G' q p) = Real.log (G q p) + (φ.val p).re + (φ.val q).re -
      (meanAgainst C σ hSmooth P A φ.val).re := by
  rw [logGreen_change C σ hSmooth P A A' hConnected φ hφ q p hpq, talkConst, hn, add_zero]

end ArithCoh.FaltingsTalk
