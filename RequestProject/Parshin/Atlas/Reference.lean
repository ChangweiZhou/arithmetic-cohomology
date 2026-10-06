module
public import RequestProject.Parshin.Atlas.Inputs
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Atlas

def referenceHeight (u v : ℝ) := 1/2*Real.log (u^2+v^2)
def finiteProximity (α t : ℝ) :=
  Real.log (Real.sqrt (1+t^2)*Real.sqrt (1+α^2)/|t-α|)
def infinityProximity (t : ℝ) := 1/2*Real.log (1+t^2)

theorem reference_height_chart {u v : ℝ} (hv : 0 < v) :
    referenceHeight u v = Real.log v+infinityProximity (u/v) := by
  have hvn := ne_of_gt hv
  have hpos : 0 < 1+(u/v)^2 := by positivity
  have hid : u^2+v^2 = v^2*(1+(u/v)^2) := by field_simp; ring
  unfold referenceHeight infinityProximity
  rw [hid,Real.log_mul (by positivity) (ne_of_gt hpos),Real.log_pow]
  norm_num
  ring

theorem reference_height_normalization {u v h J G : ℝ} (hv : 0 < v) (hG : 0 < G)
    (hh : h = 3*Real.log v-J-1/2*Real.log G) :
    h = 3*referenceHeight u v-J-1/2*Real.log ((1+(u/v)^2)^3*G) := by
  have hp : 0 < 1+(u/v)^2 := by positivity
  rw [reference_height_chart hv,Real.log_mul (by positivity) (ne_of_gt hG),Real.log_pow]
  unfold infinityProximity
  linarith

theorem chordal_distance_bound (α t : ℝ) :
    |t-α| ≤ Real.sqrt (1+t^2)*Real.sqrt (1+α^2) := by
  rw [← Real.sqrt_mul (by positivity)]
  rw [← Real.sqrt_sq_eq_abs (t-α)]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (1+t*α)]

theorem finite_proximity_nonnegative {α t : ℝ} (ht : t ≠ α) :
    0 ≤ finiteProximity α t := by
  unfold finiteProximity
  apply Real.log_nonneg
  have hd : 0 < |t-α| := abs_pos.mpr (sub_ne_zero.mpr ht)
  apply (le_div_iff₀ hd).mpr
  simpa using chordal_distance_bound α t

theorem infinity_proximity_nonnegative (t : ℝ) : 0 ≤ infinityProximity t := by
  unfold infinityProximity
  have h := Real.log_nonneg (show (1:ℝ) ≤ 1+t^2 by nlinarith [sq_nonneg t])
  linarith

theorem boundary_global_error {Δ logBoundary H A I rPoly C : ℝ}
    (hcomparison : |Δ-logBoundary| ≤ C)
    (hfactor : logBoundary = 27*H-A-6*I+rPoly) :
    Δ = 27*H-A-6*I+(rPoly+(Δ-logBoundary)) ∧
    |(rPoly+(Δ-logBoundary))-rPoly| ≤ C := by
  constructor
  · linarith
  · simpa using hcomparison

theorem local_error_bounds {cH cA cI rD re CH CA CI CD CE : ℝ}
    (hH : |cH| ≤ CH) (hA : |cA| ≤ CA) (hI : |cI| ≤ CI)
    (hD : |rD| ≤ CD) (he : |re| ≤ CE) :
    |27*cH-cA-6*cI+rD| ≤ 27*CH+CA+6*CI+CD ∧
    |9*cH-2/9*cA-11/6*cI+re| ≤ 9*CH+2/9*CA+11/6*CI+CE := by
  rcases abs_le.mp hH with ⟨hH1,hH2⟩
  rcases abs_le.mp hA with ⟨hA1,hA2⟩
  rcases abs_le.mp hI with ⟨hI1,hI2⟩
  rcases abs_le.mp hD with ⟨hD1,hD2⟩
  rcases abs_le.mp he with ⟨he1,he2⟩
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem finite_maximum {ι : Type*} [Fintype ι] [Nonempty ι] (C : ι → ℝ) :
    ∃ B : ℝ, ∀ i, C i ≤ B := by
  rcases Finset.exists_max_image Finset.univ C Finset.univ_nonempty with ⟨j,hj,hmax⟩
  exact ⟨C j,fun i => hmax i (Finset.mem_univ i)⟩
theorem reference_height_bounds {u v : ℝ} (hv : 0 < v) :
    Real.log (max |u| v) ≤ referenceHeight u v ∧
    referenceHeight u v ≤ Real.log (max |u| v)+1/2*Real.log 2 := by
  let M := max |u| v
  have hm : 0 < M := hv.trans_le (le_max_right _ _)
  have hu : |u| ≤ M := le_max_left _ _
  have hvM : v ≤ M := le_max_right _ _
  have hlow : M^2 ≤ u^2+v^2 := by
    dsimp [M]
    rcases le_total |u| v with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg u]
    · rw [max_eq_left h,sq_abs]; nlinarith [sq_nonneg v]
  have hhigh : u^2+v^2 ≤ 2*M^2 := by
    nlinarith [sq_abs u,abs_nonneg u]
  have h1 := Real.log_le_log (pow_pos hm 2) hlow
  have h2 := Real.log_le_log (by nlinarith [hlow] : 0 < u^2+v^2) hhigh
  rw [Real.log_pow] at h1
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h2
  unfold referenceHeight
  norm_num at h1 h2
  constructor <;> linarith
end ArithCoh.Parshin.Atlas
