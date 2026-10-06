module
public import RequestProject.Parshin.Atlas.Algebra
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Atlas

/-- Error bounds are attached to local expansions, not final inequalities. -/
theorem finite_region {V L Δ e J rD re μ B D E : ℝ}
    (hμ : μ < 27) (hμ0 : 0 ≤ finiteSlope μ)
    (hD : Δ = 27*V-L+rD) (he : e+12*J = 9*V-2/9*L+re)
    (hbudget : L ≤ μ*V+B) (hrD : |rD| ≤ D) (hre : |re| ≤ E) :
    e+12*J ≤ finiteSlope μ*Δ+3/(27-μ)*B+finiteSlope μ*D+E := by
  have hi := proximity_closing_identity hμ V L
  have hp : 0 ≤ 3/(27-μ) := div_nonneg (by norm_num) (by linarith)
  have hb := mul_le_mul_of_nonneg_left hbudget hp
  have hd := (abs_le.mp hrD).1
  have he' := (abs_le.mp hre).2
  have hmul := mul_le_mul_of_nonneg_left hd hμ0
  nlinarith

theorem core_region {V Δ e J rD re D E : ℝ}
    (hD : Δ = 27*V+rD) (he : e+12*J = 9*V+re)
    (hrD : |rD| ≤ D) (hre : |re| ≤ E) :
    e+12*J ≤ 1/3*Δ+1/3*D+E := by
  have hd := (abs_le.mp hrD).1
  have he' := (abs_le.mp hre).2
  linarith

theorem infinity_region {V L Δ e J rD re D E : ℝ}
    (hD : Δ = 27*V+21*L+rD) (he : e+12*J = 9*V+43/6*L+re)
    (hrD : |rD| ≤ D) (hre : |re| ≤ E) :
    e+12*J ≤ 43/126*Δ-3/14*V+43/126*D+E := by
  have hi := infinity_closing_identity V L
  have hd := (abs_le.mp hrD).1
  have he' := (abs_le.mp hre).2
  linarith

theorem finite_region_proper {V L H Δ rD cH B D T : ℝ}
    (hD : Δ = 27*V-L+rD) (hH : H = V+cH)
    (hbudget : L ≤ 21*V+B) (hrD : |rD| ≤ D) (hcH : |cH| ≤ T) :
    6*H-(B+D+6*T) ≤ Δ := by
  have hd := (abs_le.mp hrD).1
  have ht := (abs_le.mp hcH).2
  linarith

theorem core_region_proper {V H Δ rD cH D T : ℝ}
    (hV : 0 ≤ V) (hD : Δ = 27*V+rD) (hH : H = V+cH)
    (hrD : |rD| ≤ D) (hcH : |cH| ≤ T) : 6*H-(D+6*T) ≤ Δ := by
  have hd := (abs_le.mp hrD).1
  have ht := (abs_le.mp hcH).2
  linarith

theorem infinity_region_proper {V L H Δ rD cH D T : ℝ}
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hD : Δ = 27*V+21*L+rD)
    (hH : H = V+L+cH) (hrD : |rD| ≤ D) (hcH : |cH| ≤ T) :
    6*H-(D+6*T) ≤ Δ := by
  have hd := (abs_le.mp hrD).1
  have ht := (abs_le.mp hcH).2
  linarith

/-- Local expansions are obtained by substituting the chart expressions into
 the global defect formulas; their errors remain explicit. -/
theorem finite_chart_expansion {H A I V L cH cA cI rD re Δ e J : ℝ}
    (hH : H = V+cH) (hA : A = L+cA) (hI : I = cI)
    (hD : Δ = 27*H-A-6*I+rD)
    (he : e+12*J = 9*H-2/9*A-11/6*I+re) :
    Δ = 27*V-L+(27*cH-cA-6*cI+rD) ∧
    e+12*J = 9*V-2/9*L+(9*cH-2/9*cA-11/6*cI+re) := by
  constructor <;> linarith

theorem infinity_chart_expansion {H A I V L cH cA cI rD re Δ e J : ℝ}
    (hH : H = V+L+cH) (hA : A = cA) (hI : I = L+cI)
    (hD : Δ = 27*H-A-6*I+rD)
    (he : e+12*J = 9*H-2/9*A-11/6*I+re) :
    Δ = 27*V+21*L+(27*cH-cA-6*cI+rD) ∧
    e+12*J = 9*V+43/6*L+(9*cH-2/9*cA-11/6*cI+re) := by
  constructor <;> linarith
theorem infinity_two_sided {V L Δ e J rD re D E CJ : ℝ}
    (hD : Δ = 27*V+21*L+rD) (he : e+12*J = 9*V+43/6*L+re)
    (hrD : |rD| ≤ D) (hre : |re| ≤ E) (hJ : |J| ≤ CJ) :
    |Δ-(27*V+21*L)| ≤ D ∧ |e-(9*V+43/6*L)| ≤ E+12*CJ := by
  constructor
  · simpa [hD] using hrD
  · rcases abs_le.mp hre with ⟨he1,he2⟩
    rcases abs_le.mp hJ with ⟨hJ1,hJ2⟩
    apply abs_le.mpr
    constructor <;> linarith

theorem integer_tail_asymptotics {L Δ e J rD re D E CJ : ℝ}
    (hD : Δ = 21*L+rD) (he : e+12*J = 43/6*L+re)
    (hrD : |rD| ≤ D) (hre : |re| ≤ E) (hJ : |J| ≤ CJ) :
    |Δ-21*L| ≤ D ∧ |e-43/6*L| ≤ E+12*CJ := by
  simpa using infinity_two_sided (V := 0) (L := L) (by simpa using hD)
    (by simpa using he) hrD hre hJ
end ArithCoh.Parshin.Atlas
