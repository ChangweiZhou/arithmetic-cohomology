module

public import RequestProject.Jorgenson.Degeneration.PlumbingDifferentialOverlap

/-! # Actual overlap identities for arbitrary global plumbing one-forms

These identities follow from the global covector law and the quotient chart
transitions. They impose no sewing representation on the differential.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
variable (ω : Differential (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ℂ)

theorem arbitrary_read_covector (i : S.ι) {z : ℂ}
    (hz : z ∈ (differentialReadTransition B τ S i).source) :
    coefficient ω (Sum.inl i) z = deriv (differentialReadTransition B τ S i) z *
      coefficient ω (Sum.inr ()) (differentialReadTransition B τ S i z) := by
  let T := transition (differentialChart B τ S) (Sum.inl i) (Sum.inr ())
  let R := differentialReadTransition B τ S i
  have he : T ≈ R := OpenGluing.cross_lift_transition (overlap B τ)
    ((S.chart i).subtypeRestr B.exterior_nonempty)
    (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)
  have ht : z ∈ T.source := by rw [he.1]; exact hz
  have hev : (T : ℂ → ℂ) =ᶠ[𝓝 z] R := by
    filter_upwards [T.open_source.mem_nhds ht] with w hw
    exact he.2 hw
  have hc := coefficient_transform ω (Sum.inl i) (Sum.inr ()) ht
  change coefficient ω (Sum.inl i) z = deriv T z • coefficient ω (Sum.inr ()) (T z) at hc
  simpa only [hev.deriv_eq, hev.eq_of_nhds, smul_eq_mul] using hc

theorem arbitrary_first_overlap (e : S.ι) (he : S.chart e = B.first)
    (x : B.exterior) (hx : x ∈ (firstBranch B τ).source) :
    coefficient ω (Sum.inl e) (B.first x) = coefficient ω (Sum.inr ()) (B.first x) := by
  let C := (openAtlas S B.exterior B.exterior_nonempty).chart
  let z : ℂ := B.first x
  have hxs : x ∈ (C e).source := by
    change x ∈ ((S.chart e).subtypeRestr B.exterior_nonempty).source
    rw [OpenPartialHomeomorph.subtypeRestr_source, he]
    exact (firstBranch_source B τ x hx).1
  have hval : C e x = z := by change S.chart e (x : X) = B.first x; rw [he]
  have hzt : z ∈ (C e).target := hval ▸ (C e).map_source hxs
  have hinv : (C e).symm z = x := by rw [← hval]; exact (C e).left_inv hxs
  have hR : z ∈ (differentialReadTransition B τ S e).source := by
    refine ⟨hzt, ?_, ?_⟩
    · change (C e).symm z ∈ (overlap B τ).source
      rw [hinv, overlap_source]
      exact Or.inl hx
    · exact mem_univ _
  have hev := differentialRead_first_eventually B τ S e e he hR (by rwa [hinv])
  have hself : transition C e e z = z := (C e).right_inv hzt
  have hc := arbitrary_read_covector B τ S hcharts hfirst hsecond ω e hR
  rw [hev.deriv_eq, transition_deriv_self C e hzt, hev.eq_of_nhds, hself, one_mul] at hc
  exact hc

theorem arbitrary_second_overlap (e : S.ι) (he : S.chart e = B.second)
    (x : B.exterior) (hx : x ∈ (secondBranch B τ).source) :
    coefficient ω (Sum.inl e) (B.second x) = (-τ.value / (B.second x) ^ 2) *
      coefficient ω (Sum.inr ()) (τ.value / B.second x) := by
  let C := (openAtlas S B.exterior B.exterior_nonempty).chart
  let z : ℂ := B.second x
  have hxs : x ∈ (C e).source := by
    change x ∈ ((S.chart e).subtypeRestr B.exterior_nonempty).source
    rw [OpenPartialHomeomorph.subtypeRestr_source, he]
    exact (secondBranch_source B τ x hx).1
  have hval : C e x = z := by change S.chart e (x : X) = B.second x; rw [he]
  have hzt : z ∈ (C e).target := hval ▸ (C e).map_source hxs
  have hinv : (C e).symm z = x := by rw [← hval]; exact (C e).left_inv hxs
  have hR : z ∈ (differentialReadTransition B τ S e).source := by
    refine ⟨hzt, ?_, ?_⟩
    · change (C e).symm z ∈ (overlap B τ).source
      rw [hinv, overlap_source]
      exact Or.inr hx
    · exact mem_univ _
  have hev := differentialRead_second_eventually B τ S e e he hR (by rwa [hinv])
  have hself : transition C e e z = z := (C e).right_inv hzt
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num : (0 : ℝ) < 1 / 4)
    (B.exterior_norm_second x (secondBranch_source B τ x hx).1))
  have hdSwap : HasDerivAt (neckSwap τ) (-τ.value / z ^ 2) (transition C e e z) := by
    rw [hself]
    exact neckSwap_hasDerivAt τ hz0
  have hd := hdSwap.comp z
    (transition_hasDerivAt C (openAtlas S B.exterior B.exterior_nonempty).holo e e
      ⟨hzt, (C e).map_target hzt⟩)
  rw [transition_deriv_self C e hzt, mul_one] at hd
  have hc := arbitrary_read_covector B τ S hcharts hfirst hsecond ω e hR
  rw [(hd.congr_of_eventuallyEq hev).deriv, hev.eq_of_nhds] at hc
  change coefficient ω (Sum.inl e) z =
    (-τ.value / z ^ 2) * coefficient ω (Sum.inr ()) (neckSwap τ (transition C e e z)) at hc
  rw [hself] at hc
  exact hc

end ArithCoh.Jorgenson.Degeneration.Plumbing
