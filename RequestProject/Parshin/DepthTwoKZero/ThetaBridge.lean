import Mathlib.Topology.Sober
import RequestProject.Parshin.DepthTwoKZero.AnalyticBounds
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.DepthTwoKZero
/-- Actual analytic theta constants and partial sums have not been defined by
the endpoint table. This interface records the two missing analytic bridges:
interval soundness for the exact finite sums and the infinite theta tail. -/
structure ThetaRealization where
 theta : Characteristic → ℂ
 partialSum : Characteristic → ℂ
 enclosure : ∀ j,
   ((reLo j:ℝ)/(scale:ℝ) ≤ (partialSum j).re ∧
     (partialSum j).re ≤ (reHi j:ℝ)/(scale:ℝ)) ∧
   ((imLo j:ℝ)/(scale:ℝ) ≤ (partialSum j).im ∧
     (partialSum j).im ≤ (imHi j:ℝ)/(scale:ℝ))
 tail : ∀ j, ‖theta j-partialSum j‖ < (1/1000:ℝ)

theorem component_gap (j : Characteristic) (z : ℂ)
 (h : ((reLo j:ℝ)/(scale:ℝ)≤z.re ∧ z.re≤(reHi j:ℝ)/(scale:ℝ)) ∧
      ((imLo j:ℝ)/(scale:ℝ)≤z.im ∧ z.im≤(imHi j:ℝ)/(scale:ℝ))) :
 (11/20:ℝ)<‖z‖ := by
 have hs : (0:ℝ)<(scale:ℝ) := by norm_num [scale]
 have hg : (11:ℝ)*(scale:ℝ)<20*(selectedLower j:ℝ) := by exact_mod_cast interval_gap j
 have hh : (11/20:ℝ)<(selectedLower j:ℝ)/(scale:ℝ) := by
  apply (lt_div_iff₀ hs).mpr; linarith
 have hre := Complex.abs_re_le_norm z
 have him := Complex.abs_im_le_norm z
 have hrl := le_abs_self z.re
 have hru := neg_le_abs z.re
 have hil := le_abs_self z.im
 have hiu := neg_le_abs z.im
 have h0 : (reLo j:ℝ)/(scale:ℝ)≤‖z‖ := le_trans h.1.1 (le_trans hrl hre)
 have h1 : (-reHi j:ℝ)/(scale:ℝ)≤‖z‖ := by
  have hn : -(reHi j:ℝ)/(scale:ℝ)≤ -z.re := by simpa only [neg_div] using neg_le_neg h.1.2
  exact le_trans hn (le_trans hru hre)
 have h2 : (imLo j:ℝ)/(scale:ℝ)≤‖z‖ := le_trans h.2.1 (le_trans hil him)
 have h3 : (-imHi j:ℝ)/(scale:ℝ)≤‖z‖ := by
  have hn : -(imHi j:ℝ)/(scale:ℝ)≤ -z.im := by simpa only [neg_div] using neg_le_neg h.2.2
  exact le_trans hn (le_trans hiu him)
 have hmax : (selectedLower j:ℝ)/(scale:ℝ)≤‖z‖ := by
  unfold selectedLower
  push_cast
  rw [← max_div_div_right hs.le,← max_div_div_right hs.le,← max_div_div_right hs.le]
  exact max_le (max_le h0 h1) (max_le h2 h3)
 exact lt_of_lt_of_le hh hmax

theorem theta_modulus_lower (G : ThetaRealization) (j : Characteristic) :
 (1/2:ℝ)<‖G.theta j‖ := by
 have hp := component_gap j (G.partialSum j) (G.enclosure j)
 have ht := G.tail j
 have hn : ‖G.partialSum j‖≤‖G.theta j‖+‖G.theta j-G.partialSum j‖ :=
  by simpa only [norm_sub_rev] using norm_le_insert' (G.partialSum j) (G.theta j)
 linarith

theorem theta_nonzero (G : ThetaRealization) (j : Characteristic) : G.theta j≠0 := by
 intro h; have hh := theta_modulus_lower G j; rw [h,norm_zero] at hh; norm_num at hh

theorem chi18_nonzero (G : ThetaRealization) : (∏ j, G.theta j)≠0 :=
 Finset.prod_ne_zero_iff.mpr (fun j _ => theta_nonzero G j)

/-- Geometric interpretation, openness and the actual component remain inputs.
The passage from a selected point to a generic point is proved topologically. -/
structure GeometricBridge (X : Type*) [TopologicalSpace X] where
 selected : X
 generic : X
 genericPoint : IsGenericPoint generic Set.univ
 nonvanishing : Set X
 openNonvanishing : IsOpen nonvanishing
 thetaAtZero : Characteristic → ℂ
 selectedCriterion : (∏ j, thetaAtZero j)≠0 → selected∈nonvanishing
 nonhyperelliptic : X → Prop
 thetaCriterion : ∀ x∈nonvanishing, nonhyperelliptic x

theorem selected_and_generic {X : Type*} [TopologicalSpace X]
 (G : ThetaRealization) (B : GeometricBridge X) (identify : B.thetaAtZero=G.theta) :
 B.nonhyperelliptic B.selected ∧ B.nonhyperelliptic B.generic := by
 have h := chi18_nonzero G
 rw [← identify] at h
 have h0 := B.selectedCriterion h
 have hg : B.generic∈B.nonvanishing :=
  (B.genericPoint.mem_open_set_iff B.openNonvanishing).mpr ⟨B.selected,Set.mem_univ _,h0⟩
 exact ⟨B.thetaCriterion B.selected h0,B.thetaCriterion B.generic hg⟩

end ArithCoh.Parshin.DepthTwoKZero
