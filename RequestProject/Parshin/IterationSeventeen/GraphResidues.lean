import RequestProject.Parshin.IterationSeventeen.GraphMeasure

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set MeasureTheory
attribute [local instance] Measure.Subtype.measureSpace
namespace ArithCoh.Parshin.IterationSeventeen
open IterationFifteen IterationThirteen HodgePatch

theorem physical_graph_on_curve (e : ℝ) (he : 0<e) (heb : e≤1/100)
    (j : Fin 3) {x : ℂ} (hx : x∈physicalDisc e j) :
    smoothing ((e⁻¹^2:ℝ):ℂ) (physicalGraph e he heb j x).1
      (physicalGraph e he heb j x).2 1=0 := by
  fin_cases j
  · have hx' : ‖x-1‖≤1/100 := (show ‖x-1‖<1/100 by
      simpa [physicalDisc,physicalCenter,physicalRadius,dist_eq_norm] using hx).le
    exact outer_branch_actual_zero he heb (s:=1) (by norm_num) (by norm_num) hx'
  · have hx' : ‖x-(-1)‖≤1/100 := (show ‖x-(-1)‖<1/100 by
      simpa [physicalDisc,physicalCenter,physicalRadius,dist_eq_norm] using hx).le
    exact outer_branch_actual_zero he heb (s:=(-1)) (by norm_num) (by norm_num) hx'
  · have hu : ‖x/(e:ℂ)‖≤1/100 := (show ‖x/(e:ℂ)‖<1/100 by
      simpa only [Metric.mem_ball,dist_zero_right] using inner_rescale_mem he hx).le
    have h := inner_branch_actual_zero he heb hu
    have hid : (e:ℂ)*(x/(e:ℂ))=x := by
      field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt he)]
    rw [hid] at h
    exact h

theorem physical_graph_gradient_lower (e : ℝ) (he : 0<e) (heb : e≤1/100)
    (j : Fin 3) {x : ℂ} (hx : x∈physicalDisc e j) :
    1 < ‖smoothingDy ((e⁻¹^2:ℝ):ℂ) (physicalGraph e he heb j x).1
      (physicalGraph e he heb j x).2 1‖ := by
  have hn : ‖(e:ℂ)‖=e := by simp [Complex.norm_real,abs_of_pos he]
  fin_cases j
  · have hx' : ‖x-1‖≤1/100 := (show ‖x-1‖<1/100 by
      simpa [physicalDisc,physicalCenter,physicalRadius,dist_eq_norm] using hx).le
    have h := outer_derivative_lower he heb (s:=1) (by norm_num) (by norm_num) hx'
      (outer_branch_spec he heb (s:=1) (by norm_num) (by norm_num) hx').1.le
    rw [outer_derivative_actual _ _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt he))] at h
    simp only [← Complex.ofReal_inv,← Complex.ofReal_pow,norm_mul,hn] at h
    change 1<‖smoothingDy ((e⁻¹^2:ℝ):ℂ) x ((e:ℂ)*plusRoot e he heb x) 1‖
    dsimp [plusRoot] at *
    nlinarith [norm_nonneg (smoothingDy ((e⁻¹^2:ℝ):ℂ) x ((e:ℂ)*plusRoot e he heb x) 1)]
  · have hx' : ‖x-(-1)‖≤1/100 := (show ‖x-(-1)‖<1/100 by
      simpa [physicalDisc,physicalCenter,physicalRadius,dist_eq_norm] using hx).le
    have h := outer_derivative_lower he heb (s:=(-1)) (by norm_num) (by norm_num) hx'
      (outer_branch_spec he heb (s:=(-1)) (by norm_num) (by norm_num) hx').1.le
    rw [outer_derivative_actual _ _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt he))] at h
    simp only [← Complex.ofReal_inv,← Complex.ofReal_pow,norm_mul,hn] at h
    change 1<‖smoothingDy ((e⁻¹^2:ℝ):ℂ) x ((e:ℂ)*minusRoot e he heb x) 1‖
    dsimp [minusRoot] at *
    nlinarith [norm_nonneg (smoothingDy ((e⁻¹^2:ℝ):ℂ) x ((e:ℂ)*minusRoot e he heb x) 1)]
  · have hu : ‖x/(e:ℂ)‖≤1/100 := (show ‖x/(e:ℂ)‖<1/100 by
      simpa only [Metric.mem_ball,dist_zero_right] using inner_rescale_mem he hx).le
    have h := inner_derivative_lower he heb hu (inner_branch_spec he heb hu).1.le
    rw [inner_derivative_actual _ _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt he))] at h
    have hxid : (e:ℂ)*(x/(e:ℂ))=x := by field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt he)]
    rw [hxid] at h
    simp only [← Complex.ofReal_inv,← Complex.ofReal_pow] at h
    change 1<‖smoothingDy ((e⁻¹^2:ℝ):ℂ) x (innerBranch e he heb (x/(e:ℂ))) 1‖
    linarith

theorem physical_graph_coordinate_bounds (e : ℝ) (he : 0<e) (heb : e≤1/100)
    (j : Fin 3) {x : ℂ} (hx : x∈physicalDisc e j) :
    ‖(physicalGraph e he heb j x).1‖≤2 ∧ ‖(physicalGraph e he heb j x).2‖≤2 := by
  have hn : ‖(e:ℂ)‖=e := by simp [Complex.norm_real,abs_of_pos he]
  fin_cases j
  · have hx' : ‖x-1‖≤1/100 := (show ‖x-1‖<1/100 by
      simpa [physicalDisc,physicalCenter,physicalRadius,dist_eq_norm] using hx).le
    have hxn := (near_signed_one_bounds (s:=1) (by norm_num) (by norm_num) hx').1
    have hzn := outer_branch_coordinate_bound he heb (s:=1) (by norm_num) (by norm_num) hx'
    change ‖x‖≤2 ∧ ‖(e:ℂ)*plusRoot e he heb x‖≤2
    rw [norm_mul,hn]
    dsimp [plusRoot] at *
    constructor <;> nlinarith
  · have hx' : ‖x-(-1)‖≤1/100 := (show ‖x-(-1)‖<1/100 by
      simpa [physicalDisc,physicalCenter,physicalRadius,dist_eq_norm] using hx).le
    have hxn := (near_signed_one_bounds (s:=(-1)) (by norm_num) (by norm_num) hx').1
    have hzn := outer_branch_coordinate_bound he heb (s:=(-1)) (by norm_num) (by norm_num) hx'
    change ‖x‖≤2 ∧ ‖(e:ℂ)*minusRoot e he heb x‖≤2
    rw [norm_mul,hn]
    dsimp [minusRoot] at *
    constructor <;> nlinarith
  · have hu : ‖x/(e:ℂ)‖≤1/100 := (show ‖x/(e:ℂ)‖<1/100 by
      simpa only [Metric.mem_ball,dist_zero_right] using inner_rescale_mem he hx).le
    have hxn : ‖x‖<e/100 := by simpa [physicalDisc,physicalCenter,physicalRadius] using hx
    have hzn := (inner_branch_coordinate_bounds he heb hu).2
    change ‖x‖≤2 ∧ ‖innerBranch e he heb (x/(e:ℂ))‖≤2
    constructor <;> linarith

theorem physical_residue_bound (e : ℝ) (he : 0<e) (heb : e≤1/100)
    (j i : Fin 3) {x : ℂ} (hx : x∈physicalDisc e j) :
    ‖pencilResidues (e⁻¹^2) i (physicalGraph e he heb j x)‖≤2 := by
  have hd := physical_graph_gradient_lower e he heb j hx
  obtain ⟨hx0,hy0⟩ := physical_graph_coordinate_bounds e he heb j hx
  unfold pencilResidues
  rw [norm_div]
  apply (div_le_iff₀ (by linarith : 0<‖smoothingDy ((e⁻¹^2:ℝ):ℂ)
    (physicalGraph e he heb j x).1 (physicalGraph e he heb j x).2 1‖)).mpr
  fin_cases i
  · change ‖(physicalGraph e he heb j x).1‖≤2*_
    linarith
  · change ‖(physicalGraph e he heb j x).2‖≤2*_
    linarith
  · change ‖(1:ℂ)‖≤2*_
    norm_num only [norm_one]
    linarith

theorem physical_residue_continuous (e : ℝ) (he : 0<e) (heb : e≤1/100) (j i : Fin 3) :
    Continuous (fun x : physicalDisc e j =>
      pencilResidues (e⁻¹^2) i (physicalGraph e he heb j x)) := by
  have hg := (physical_graph_continuous e he heb j).restrict
  have hn : Continuous (fun x : physicalDisc e j =>
      ![(physicalGraph e he heb j x).1,(physicalGraph e he heb j x).2,1] i) := by
    fin_cases i
    · exact hg.fst
    · exact hg.snd
    · exact continuous_const
  have hfst : Continuous (fun x : physicalDisc e j => (physicalGraph e he heb j x).1) := hg.fst
  have hsnd : Continuous (fun x : physicalDisc e j => (physicalGraph e he heb j x).2) := hg.snd
  have hd : Continuous (fun x : physicalDisc e j => smoothingDy ((e⁻¹^2:ℝ):ℂ)
      (physicalGraph e he heb j x).1 (physicalGraph e he heb j x).2 1) := by
    unfold smoothingDy nodeDy
    fun_prop
  exact hn.div hd (fun x => norm_pos_iff.mp
    (lt_trans (by norm_num : (0:ℝ)<1) (physical_graph_gradient_lower e he heb j x.property)))

theorem graph_residue_products_integrable (e : ℝ) (he : 0<e) (heb : e≤1/100) (i k : Fin 3) :
    Integrable (fun p => star (pencilResidues (e⁻¹^2) i p)*pencilResidues (e⁻¹^2) k p)
      (graphPatchMeasure e he heb) := by
  apply integrable_finset_sum_measure.mpr
  intro j hj
  apply (physical_graph_embedding e he heb j).integrable_map_iff.mpr
  have hc := (physical_residue_continuous e he heb j i).star.mul
    (physical_residue_continuous e he heb j k)
  apply (integrable_const (4:ℝ)).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change ‖star (pencilResidues (e⁻¹^2) i (physicalGraph e he heb j x))*
    pencilResidues (e⁻¹^2) k (physicalGraph e he heb j x)‖≤4
  rw [norm_mul,norm_star]
  calc _ ≤ (2:ℝ)*2 := by gcongr <;> exact physical_residue_bound e he heb j _ x.property
       _ = _ := by norm_num

end ArithCoh.Parshin.IterationSeventeen
