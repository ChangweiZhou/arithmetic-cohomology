import RequestProject.Parshin.IterationSeventeen.ActualBranches

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.IterationSeventeen
open IterationFifteen HodgePatch IterationThirteen

def plusRoot (e : ℝ) (he : 0<e) (heb : e≤1/100) (x : ℂ) : ℂ :=
  outerBranch e he heb 1 (by norm_num) (by norm_num) x
def minusRoot (e : ℝ) (he : 0<e) (heb : e≤1/100) (x : ℂ) : ℂ :=
  outerBranch e he heb (-1) (by norm_num) (by norm_num) x

theorem outer_branch_coordinate_bound {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {s x : ℂ} (hs : ‖s‖=1) (hsq : s^2=1) (hx : ‖x-s‖≤1/100) :
    ‖outerBranch e he heb s hs hsq x‖<38/25 := by
  have hb := (outer_branch_spec he heb hs hsq hx).1
  have hi := norm_le_insert outerCenter (outerBranch e he heb s hs hsq x)
  rw [norm_sub_rev,outer_center_norm] at hi
  linarith [sqrt_two_bounds.2]

theorem inner_branch_coordinate_bounds {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u : ℂ} (hu : ‖u‖≤1/100) :
    9/10<‖innerBranch e he heb u‖ ∧ ‖innerBranch e he heb u‖<11/10 := by
  have hb := (inner_branch_spec he heb hu).1
  have hi := norm_le_insert innerCenter (innerBranch e he heb u)
  rw [norm_sub_rev,inner_center_norm] at hi
  have hi' := norm_le_insert (innerBranch e he heb u) innerCenter
  rw [inner_center_norm] at hi'
  constructor <;> linarith

theorem outer_branch_actual_zero {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {s x : ℂ} (hs : ‖s‖=1) (hsq : s^2=1) (hx : ‖x-s‖≤1/100) :
    smoothing ((e⁻¹^2:ℝ):ℂ) x ((e:ℂ)*outerBranch e he heb s hs hsq x) 1=0 := by
  simp only [Complex.ofReal_pow,Complex.ofReal_inv]
  rw [actual_outer_chart _ _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt he))]
  exact (outer_branch_spec he heb hs hsq hx).2

theorem inner_branch_actual_zero {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u : ℂ} (hu : ‖u‖≤1/100) :
    smoothing ((e⁻¹^2:ℝ):ℂ) ((e:ℂ)*u) (innerBranch e he heb u) 1=0 := by
  simp only [Complex.ofReal_pow,Complex.ofReal_inv]
  rw [actual_inner_chart _ _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt he))]
  exact (inner_branch_spec he heb hu).2

theorem outer_branch_actual_gradient_ne {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {s x : ℂ} (hs : ‖s‖=1) (hsq : s^2=1) (hx : ‖x-s‖≤1/100) :
    smoothingDy ((e⁻¹^2:ℝ):ℂ) x ((e:ℂ)*outerBranch e he heb s hs hsq x) 1≠0 := by
  have hb := (outer_branch_spec he heb hs hsq hx).1
  have hd := outer_derivative_lower he heb hs hsq hx hb.le
  rw [outer_derivative_actual _ _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt he))] at hd
  simp only [← Complex.ofReal_inv,← Complex.ofReal_pow] at hd
  intro hz
  rw [hz,mul_zero,norm_zero] at hd
  norm_num at hd

theorem inner_branch_actual_gradient_ne {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u : ℂ} (hu : ‖u‖≤1/100) :
    smoothingDy ((e⁻¹^2:ℝ):ℂ) ((e:ℂ)*u) (innerBranch e he heb u) 1≠0 := by
  have hb := (inner_branch_spec he heb hu).1
  have hd := inner_derivative_lower he heb hu hb.le
  rw [inner_derivative_actual _ _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt he))] at hd
  simp only [← Complex.ofReal_inv,← Complex.ofReal_pow] at hd
  intro hz
  rw [hz,norm_zero] at hd
  norm_num at hd

def actualPatchPoints (e : ℝ) (he : 0<e) (heb : e≤1/100)
    (up um u0 : ℂ) : Fin 3 → ℂ × ℂ :=
  pencilPatchPoints e up um u0 (plusRoot e he heb (1+up))
    (minusRoot e he heb (-1+um)) (innerBranch e he heb u0)

/-- Three actual points of the curve, with all root-existence and residue
denominator nonvanishing premises discharged. -/
theorem actual_patch_points_on_curve {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {up um u0 : ℂ} (hup : ‖up‖≤1/100) (hum : ‖um‖≤1/100) (hu0 : ‖u0‖≤1/100)
    (j : Fin 3) :
    smoothing ((e⁻¹^2:ℝ):ℂ) (actualPatchPoints e he heb up um u0 j).1
      (actualPatchPoints e he heb up um u0 j).2 1=0 := by
  fin_cases j
  · change smoothing ((e⁻¹^2:ℝ):ℂ) (1+up) ((e:ℂ)*plusRoot e he heb (1+up)) 1=0
    exact outer_branch_actual_zero he heb (s:=1) (by norm_num) (by norm_num) (by simpa using hup)
  · change smoothing ((e⁻¹^2:ℝ):ℂ) (-1+um) ((e:ℂ)*minusRoot e he heb (-1+um)) 1=0
    exact outer_branch_actual_zero he heb (s:=(-1)) (by norm_num) (by norm_num) (by simpa using hum)
  · change smoothing ((e⁻¹^2:ℝ):ℂ) ((e:ℂ)*u0) (innerBranch e he heb u0) 1=0
    exact inner_branch_actual_zero he heb hu0

theorem actual_patch_residue_determinant_lower {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {up um u0 : ℂ} (hup : ‖up‖≤1/100) (hum : ‖um‖≤1/100) (hu0 : ‖u0‖≤1/100) :
    e^2/96 < ‖(evaluationMatrix (pencilResidues (e⁻¹^2))
      (actualPatchPoints e he heb up um u0)).det‖ := by
  have hxp : ‖(1:ℂ)+up-1‖≤1/100 := by simpa using hup
  have hxm : ‖(-1:ℂ)+um-(-1)‖≤1/100 := by simpa using hum
  obtain ⟨hvlo,hvhi⟩ := inner_branch_coordinate_bounds he heb hu0
  apply pencil_residue_determinant_lower he heb hup hum hu0
    (outer_branch_coordinate_bound he heb (s:=1) (by norm_num) (by norm_num) hxp).le
    (outer_branch_coordinate_bound he heb (s:=(-1)) (by norm_num) (by norm_num) hxm).le hvlo.le hvhi.le
  · exact outer_branch_actual_gradient_ne he heb (s:=1) (by norm_num) (by norm_num) hxp
  · exact outer_branch_actual_gradient_ne he heb (s:=(-1)) (by norm_num) (by norm_num) hxm
  · exact inner_branch_actual_gradient_ne he heb hu0

end ArithCoh.Parshin.IterationSeventeen
