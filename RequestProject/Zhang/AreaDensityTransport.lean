import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Transporting an area density between holomorphic atlases

An area density on a Riemann surface is given, in an atlas `ψ`, by smooth
positive weights `ρ_j` with `ρ_j(z) = |T'(z)|² ρ_{j'}(T z)` for the holomorphic
transitions `T = ψ_{j'} ∘ ψ_j⁻¹`. Given a second atlas `φ` whose mixed
transitions with `ψ` are holomorphic in both directions, we transport the
density:

  `W_k(z) = |T_{kj}'(z)|² ρ_j(T_{kj} z)`, `T_{kj} = ψ_j ∘ φ_k⁻¹`,

for any `ψ`-chart `j` containing the point. We prove that `W_k` does not
depend on `j` (`transportFormula_indep`), and that it is positive
(`transportWeight_pos`), smooth (`transportWeight_smooth`), and satisfies
the transition law of the atlas `φ` (`transportWeight_transition`).

This is used to move `A = c₁(h)/deg` from the frame atlas of a line bundle `L`
to the frame atlas of `O_X` (`AreaDensityTransportFibre.lean`).
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology
open Filter Set

namespace ArithCoh.Zhang

variable {X : Type*} [TopologicalSpace X] {I J : Type*}
  (φ : I → OpenPartialHomeomorph X ℂ) (ψ : J → OpenPartialHomeomorph X ℂ)

/-- The mixed transition `ψ_j ∘ φ_k⁻¹`. -/
abbrev mixT (k : I) (j : J) : OpenPartialHomeomorph ℂ ℂ := (φ k).symm.trans (ψ j)

/-- The transported formula through the chart `j`. -/
def transportFormula (ρ : J → ℂ → ℝ) (k : I) (j : J) (z : ℂ) : ℝ :=
  Complex.normSq (deriv (mixT φ ψ k j) z) * ρ j (mixT φ ψ k j z)

variable {φ ψ}

theorem mixT_mem_source {k : I} {j : J} {z : ℂ} (hz : z ∈ (φ k).target)
    (hq : (φ k).symm z ∈ (ψ j).source) : z ∈ (mixT φ ψ k j).source :=
  ⟨hz, hq⟩

/-- Composition of transitions agrees near `z`: `T_{k j₂} = T_{j₁ j₂} ∘ T_{k j₁}`. -/
theorem mixT_comp_eventually {k : I} {j₁ j₂ : J} {z : ℂ} (hz : z ∈ (φ k).target)
    (h₁ : (φ k).symm z ∈ (ψ j₁).source) (h₂ : (φ k).symm z ∈ (ψ j₂).source) :
    (mixT φ ψ k j₂ : ℂ → ℂ) =ᶠ[𝓝 z] ((ψ j₁).symm.trans (ψ j₂)) ∘ (mixT φ ψ k j₁) := by
  filter_upwards [(mixT φ ψ k j₁).open_source.mem_nhds (mixT_mem_source hz h₁)] with y hy
  have hy1 : (φ k).symm y ∈ (ψ j₁).source := hy.2
  simp only [mixT, Function.comp_apply, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  rw [(ψ j₁).left_inv hy1]

theorem mixT_comp_value {k : I} {j₁ j₂ : J} {z : ℂ}
    (h₁ : (φ k).symm z ∈ (ψ j₁).source) :
    ((ψ j₁).symm.trans (ψ j₂)) (mixT φ ψ k j₁ z) = mixT φ ψ k j₂ z := by
  simp only [mixT, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  rw [(ψ j₁).left_inv h₁]

theorem mixT_value_mem_source {k : I} {j₁ j₂ : J} {z : ℂ} (hz : z ∈ (φ k).target)
    (h₁ : (φ k).symm z ∈ (ψ j₁).source) (h₂ : (φ k).symm z ∈ (ψ j₂).source) :
    mixT φ ψ k j₁ z ∈ ((ψ j₁).symm.trans (ψ j₂)).source := by
  refine ⟨(ψ j₁).map_source h₁, ?_⟩
  change (ψ j₁).symm ((ψ j₁) ((φ k).symm z)) ∈ (ψ j₂).source
  rw [(ψ j₁).left_inv h₁]; exact h₂

variable (ρ : J → ℂ → ℝ)
  (hψana : ∀ j j', AnalyticOnNhd ℂ ((ψ j).symm.trans (ψ j')) ((ψ j).symm.trans (ψ j')).source)
  (hmix : ∀ k j, AnalyticOnNhd ℂ (mixT φ ψ k j) (mixT φ ψ k j).source)
  (hρtrans : ∀ j j' z, z ∈ ((ψ j).symm.trans (ψ j')).source →
    ρ j z = Complex.normSq (deriv ((ψ j).symm.trans (ψ j')) z) *
      ρ j' (((ψ j).symm.trans (ψ j')) z))

include hψana hmix hρtrans in
/-- **The transported formula does not depend on the auxiliary chart.** -/
theorem transportFormula_indep {k : I} {j₁ j₂ : J} {z : ℂ} (hz : z ∈ (φ k).target)
    (h₁ : (φ k).symm z ∈ (ψ j₁).source) (h₂ : (φ k).symm z ∈ (ψ j₂).source) :
    transportFormula φ ψ ρ k j₁ z = transportFormula φ ψ ρ k j₂ z := by
  unfold transportFormula
  have hw := mixT_value_mem_source hz h₁ h₂
  rw [hρtrans j₁ j₂ _ hw, mixT_comp_value h₁]
  have hderiv : deriv (mixT φ ψ k j₂) z =
      deriv ((ψ j₁).symm.trans (ψ j₂)) (mixT φ ψ k j₁ z) * deriv (mixT φ ψ k j₁) z := by
    rw [(mixT_comp_eventually hz h₁ h₂).deriv_eq]
    exact deriv_comp z ((hψana j₁ j₂ _ hw).differentiableAt)
      ((hmix k j₁ z (mixT_mem_source hz h₁)).differentiableAt)
  rw [hderiv, Complex.normSq_mul]
  ring

variable (φ ψ) in
open Classical in
/-- **The transported weight** on the chart `k` of `φ` (`1` off the cover). -/
def transportWeight (k : I) (z : ℂ) : ℝ :=
  if h : ∃ j, (φ k).symm z ∈ (ψ j).source then transportFormula φ ψ ρ k h.choose z else 1

include hψana hmix hρtrans in
theorem transportWeight_eq {k : I} {j : J} {z : ℂ} (hz : z ∈ (φ k).target)
    (hj : (φ k).symm z ∈ (ψ j).source) :
    transportWeight φ ψ ρ k z = transportFormula φ ψ ρ k j z := by
  have h : ∃ j, (φ k).symm z ∈ (ψ j).source := ⟨j, hj⟩
  unfold transportWeight
  rw [dif_pos h]
  exact transportFormula_indep ρ hψana hmix hρtrans hz h.choose_spec hj

variable (hmix' : ∀ k j, AnalyticOnNhd ℂ (mixT φ ψ k j).symm (mixT φ ψ k j).target)
  (hρpos : ∀ j z, z ∈ (ψ j).target → 0 < ρ j z)
  (hcover : ∀ x, ∃ j, x ∈ (ψ j).source)

include hψana hmix hρtrans hmix' hρpos hcover in
/-- The transported weight is positive on the chart. -/
theorem transportWeight_pos {k : I} {z : ℂ} (hz : z ∈ (φ k).target) :
    0 < transportWeight φ ψ ρ k z := by
  obtain ⟨j, hj⟩ := hcover ((φ k).symm z)
  rw [transportWeight_eq ρ hψana hmix hρtrans hz hj]
  unfold transportFormula
  have hs := mixT_mem_source (ψ := ψ) hz hj
  refine mul_pos (Complex.normSq_pos.mpr ?_) (hρpos j _ ((mixT φ ψ k j).map_source hs).1)
  -- the derivative of a local biholomorphism does not vanish
  intro h0
  set T := mixT φ ψ k j
  have hinv : (T.symm ∘ T : ℂ → ℂ) =ᶠ[𝓝 z] id := by
    filter_upwards [T.open_source.mem_nhds hs] with y hy
    exact T.left_inv hy
  have hd := hinv.deriv_eq
  rw [deriv_id, deriv_comp z ((hmix' k j _ (T.map_source hs)).differentiableAt)
    ((hmix k j z hs).differentiableAt), h0, mul_zero] at hd
  exact zero_ne_one hd

include hψana hmix hρtrans in
/-- **Transition law of the transported weight** in the atlas `φ`. -/
theorem transportWeight_transition (hφana : ∀ k k', AnalyticOnNhd ℂ ((φ k).symm.trans (φ k'))
      ((φ k).symm.trans (φ k')).source)
    (hcover : ∀ x, ∃ j, x ∈ (ψ j).source) (k k' : I) (z : ℂ)
    (hz : z ∈ ((φ k).symm.trans (φ k')).source) :
    transportWeight φ ψ ρ k z =
      Complex.normSq (deriv ((φ k).symm.trans (φ k')) z) *
        transportWeight φ ψ ρ k' (((φ k).symm.trans (φ k')) z) := by
  set S := (φ k).symm.trans (φ k')
  have hz' : z ∈ (φ k).target ∧ (φ k).symm z ∈ (φ k').source := hz
  set q := (φ k).symm z
  obtain ⟨j, hj⟩ := hcover q
  have hSz : (φ k').symm (S z) = q := by
    change (φ k').symm ((φ k') ((φ k).symm z)) = _; exact (φ k').left_inv hz'.2
  have hSzt : S z ∈ (φ k').target := (φ k').map_source hz'.2
  have hj' : (φ k').symm (S z) ∈ (ψ j).source := by rw [hSz]; exact hj
  rw [transportWeight_eq ρ hψana hmix hρtrans hz'.1 hj,
    transportWeight_eq ρ hψana hmix hρtrans hSzt hj']
  unfold transportFormula
  have hval : mixT φ ψ k' j (S z) = mixT φ ψ k j z := by
    change (ψ j) ((φ k').symm (S z)) = (ψ j) ((φ k).symm z); rw [hSz]
  have hev : (mixT φ ψ k j : ℂ → ℂ) =ᶠ[𝓝 z] (mixT φ ψ k' j) ∘ S := by
    filter_upwards [S.open_source.mem_nhds hz] with y hy
    have hy' : y ∈ (φ k).target ∧ (φ k).symm y ∈ (φ k').source := hy
    change (ψ j) ((φ k).symm y) = (ψ j) ((φ k').symm ((φ k') ((φ k).symm y)))
    rw [(φ k').left_inv hy'.2]
  have hderiv : deriv (mixT φ ψ k j) z = deriv (mixT φ ψ k' j) (S z) * deriv S z := by
    rw [hev.deriv_eq]
    exact deriv_comp z ((hmix k' j _ (mixT_mem_source hSzt hj')).differentiableAt)
      ((hφana k k' z hz).differentiableAt)
  rw [hderiv, hval, Complex.normSq_mul]
  ring

include hψana hmix hρtrans in
/-- **The transported weight is smooth** on the chart. -/
theorem transportWeight_smooth
    (hρsmooth : ∀ j, ContDiffOn ℝ ∞ (ρ j) (ψ j).target)
    (hcover : ∀ x, ∃ j, x ∈ (ψ j).source) (k : I) :
    ContDiffOn ℝ ∞ (transportWeight φ ψ ρ k) (φ k).target := by
  refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
  obtain ⟨j, hj⟩ := hcover ((φ k).symm z)
  set T := mixT φ ψ k j
  have hs : z ∈ T.source := mixT_mem_source hz hj
  refine ⟨T.source, T.open_source, hs, ?_⟩
  have heq : EqOn (transportWeight φ ψ ρ k) (transportFormula φ ψ ρ k j) ((φ k).target ∩ T.source) :=
    fun y hy => transportWeight_eq ρ hψana hmix hρtrans hy.1 hy.2.2
  refine ContDiffOn.congr ?_ heq
  have hT : AnalyticOnNhd ℂ T T.source := hmix k j
  have hTs : ContDiffOn ℝ ∞ T T.source :=
    (hT.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  have hdT : ContDiffOn ℝ ∞ (deriv T) T.source :=
    ((hT.deriv).contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  have hnorm : ContDiffOn ℝ ∞ (fun y => Complex.normSq (deriv T y)) T.source := by
    have : (fun y => Complex.normSq (deriv T y)) =
        fun y => (deriv T y).re * (deriv T y).re + (deriv T y).im * (deriv T y).im := by
      funext y; rfl
    rw [this]
    have hre := Complex.reCLM.contDiff.comp_contDiffOn hdT
    have him := Complex.imCLM.contDiff.comp_contDiffOn hdT
    exact (hre.mul hre).add (him.mul him)
  have hρT : ContDiffOn ℝ ∞ (fun y => ρ j (T y)) T.source :=
    (hρsmooth j).comp hTs fun y hy => T.map_source hy |>.1
  exact (hnorm.mul hρT).mono inter_subset_right

end ArithCoh.Zhang
