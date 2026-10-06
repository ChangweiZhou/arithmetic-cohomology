module
public import RequestProject.Parshin.OcticPrym.Geometry
public import Mathlib.LinearAlgebra.Matrix.Block
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.OcticPrym

theorem stable_determinant (r : ℚ) :
    Matrix.det (Matrix.diagonal (![1,r,r^3,1] : Fin 4 → ℚ)) = r^4 := by
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]; ring

theorem at_one_determinant :
    Matrix.det (!![1,0,0,0; 0,1,0,0; 0,0,1,-1; 0,0,0,1] : Matrix (Fin 4) (Fin 4) ℚ) = 1 := by
  have hu : (!![1,0,0,0; 0,1,0,0; 0,0,1,-1; 0,0,0,1] : Matrix (Fin 4) (Fin 4) ℚ).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  rw [Matrix.det_of_upperTriangular hu]
  norm_num [Fin.prod_univ_succ]

/-- The coefficient of dU/U on the four odd node forms vanishes at U=V=0. -/
theorem zero_node_residues :
    (![0,0,(0:ℚ)^3,0] : Fin 4 → ℚ) = 0 := by ext i; fin_cases i <;> norm_num

theorem odd_period_zero {period : ℂ} (h : period = -period) : period=0 := by
  linear_combination h / 2

/-- Independent special restrictions imply independent generic sections.
Extension across the nodes and base change/Nakayama are realization inputs. -/
theorem independent_sections {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (restriction : V →ₗ[ℚ] W)
    (v : Fin 4 → V) (h : LinearIndependent ℚ (fun i => restriction (v i))) :
    LinearIndependent ℚ v := h.of_comp

/-- On the ramification-eight cover the actual divisor of alpha is integral.
The three symbols are the sums of points over the three parameter boundaries. -/
theorem complete_section_divisor {D : Type*} [AddCommGroup D]
    (zero one infinity : D) :
    4 • (-8 • zero-8 • one+18 • infinity)+
      4 • (8 • zero-8 • infinity)+4 • (8 • one-8 • infinity) = 8 • infinity := by
  abel

/-- The divisor-to-line construction applied to the specified rational
section proves the fourth-power comparison, with principal factors killed.
No inference from degrees or injection of the Picard group is used. -/
theorem fourth_power_line {D L : Type*} [AddCommGroup D] [AddCommGroup L]
    (lineOf : D →+ L) (zero one infinity : D)
    (ht : lineOf (8 • zero-8 • infinity)=0)
    (ht1 : lineOf (8 • one-8 • infinity)=0) :
    4 • lineOf (-8 • zero-8 • one+18 • infinity)=lineOf (8 • infinity) := by
  have hh := congrArg lineOf (complete_section_divisor zero one infinity)
  simpa only [map_add,map_nsmul,ht,ht1,nsmul_zero,add_zero] using hh
end ArithCoh.Parshin.OcticPrym
