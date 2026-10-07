import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymArakelovSeparating

/-- The actual weighted Laplacian of a single edge of resistance `L`. -/
def edgeLaplacian (L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / L, -(1 / L); -(1 / L), 1 / L]

/-- The two vertex columns in the log-Green convention. -/
def vertexGreen (a b L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-b^2 * L, a*b*L; a*b*L, -a^2*L]

theorem edge_laplacian_mulVec (L : ℝ) (v : Fin 2 → ℝ) :
    (edgeLaplacian L).mulVec v =
      ![(v 0-v 1)/L, (v 1-v 0)/L] := by
  ext i
  fin_cases i <;> simp [edgeLaplacian, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] <;> ring

theorem edge_laplacian_energy (L : ℝ) (v : Fin 2 → ℝ) :
    dotProduct v ((edgeLaplacian L).mulVec v) = (v 0-v 1)^2/L := by
  rw [edge_laplacian_mulVec]
  simp [dotProduct, Fin.sum_univ_two]
  ring

theorem edge_laplacian_energy_nonneg (L : ℝ) (hL : 0 < L) (v : Fin 2 → ℝ) :
    0 ≤ dotProduct v ((edgeLaplacian L).mulVec v) := by
  rw [edge_laplacian_energy]
  exact div_nonneg (sq_nonneg _) hL.le

theorem green_left_difference (a b L : ℝ) (hab : a+b=1) :
    vertexGreen a b L 0 0-vertexGreen a b L 1 0 = -b*L := by
  have hb : b=1-a := by linarith
  subst b
  simp [vertexGreen]
  ring

theorem green_right_difference (a b L : ℝ) (hab : a+b=1) :
    vertexGreen a b L 0 1-vertexGreen a b L 1 1 = a*L := by
  have hb : b=1-a := by linarith
  subst b
  simp [vertexGreen]
  ring

theorem green_left_mean_zero (a b L : ℝ) :
    a*vertexGreen a b L 0 0+b*vertexGreen a b L 1 0=0 := by
  simp [vertexGreen]
  ring

theorem green_right_mean_zero (a b L : ℝ) :
    a*vertexGreen a b L 0 1+b*vertexGreen a b L 1 1=0 := by
  simp [vertexGreen]
  ring

theorem green_left_laplacian (a b L : ℝ) (hab : a+b=1) (hL : L ≠ 0) :
    (edgeLaplacian L).mulVec (fun i => vertexGreen a b L i 0) =
      ![a-1,b] := by
  have hb : b=1-a := by linarith
  subst b
  rw [edge_laplacian_mulVec]
  ext i
  fin_cases i <;> simp [vertexGreen] <;> field_simp <;> ring

theorem green_right_laplacian (a b L : ℝ) (hab : a+b=1) (hL : L ≠ 0) :
    (edgeLaplacian L).mulVec (fun i => vertexGreen a b L i 1) =
      ![a,b-1] := by
  have hb : b=1-a := by linarith
  subst b
  rw [edge_laplacian_mulVec]
  ext i
  fin_cases i <;> simp [vertexGreen] <;> field_simp <;> ring

/-- A mean-zero function is determined by its edge difference. Positivity of
the masses is unnecessary for this linear uniqueness statement. -/
theorem normalized_edge_solution_unique (a b d : ℝ) (hab : a+b=1)
    (v : Fin 2 → ℝ) (hd : v 0-v 1=d) (hm : a*v 0+b*v 1=0) :
    v = ![b*d,-a*d] := by
  ext i
  fin_cases i <;> simp
  · linear_combination hm+b*hd-v 0*hab
  · linear_combination hm-a*hd-v 1*hab

theorem green_left_unique (a b L : ℝ) (hab : a+b=1) (hL : L ≠ 0)
    (v : Fin 2 → ℝ)
    (he : (edgeLaplacian L).mulVec v=![a-1,b])
    (hm : a*v 0+b*v 1=0) :
    v = fun i => vertexGreen a b L i 0 := by
  have he₀ := congrFun he 0
  rw [edge_laplacian_mulVec] at he₀
  simp only [Matrix.cons_val_zero] at he₀
  have hd : v 0-v 1 = -b*L := by
    have hx := (div_eq_iff hL).mp he₀
    calc
      v 0-v 1 = (a-1)*L := hx
      _ = -b*L := by
        have hb : b=1-a := by linarith
        rw [hb]
        ring
  rw [normalized_edge_solution_unique a b (-b*L) hab v hd hm]
  ext i
  fin_cases i <;> simp [vertexGreen] <;> ring

theorem green_right_unique (a b L : ℝ) (hab : a+b=1) (hL : L ≠ 0)
    (v : Fin 2 → ℝ)
    (he : (edgeLaplacian L).mulVec v=![a,b-1])
    (hm : a*v 0+b*v 1=0) :
    v = fun i => vertexGreen a b L i 1 := by
  have he₀ := congrFun he 0
  rw [edge_laplacian_mulVec] at he₀
  simp only [Matrix.cons_val_zero] at he₀
  have hd : v 0-v 1 = a*L := (div_eq_iff hL).mp he₀
  rw [normalized_edge_solution_unique a b (a*L) hab v hd hm]
  ext i
  fin_cases i <;> simp [vertexGreen] <;> ring

theorem vertex_green_symmetric (a b L : ℝ) :
    (vertexGreen a b L).transpose=vertexGreen a b L := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vertexGreen]

/-- Diagonal endpoint interpolation plus the bridge correction. This is a
finite graph model, not an assertion about an actual curve's Green function. -/
def diagonalBridgeGreen (a b L r : ℝ) : ℝ :=
  (1-r)^2 * vertexGreen a b L 0 0 +
  2*r*(1-r) * vertexGreen a b L 0 1 +
  r^2 * vertexGreen a b L 1 1-r*(1-r)*L

theorem diagonal_bridge_green_affine (a b L r : ℝ) (hab : a+b=1) :
    diagonalBridgeGreen a b L r = -b^2*L+(b-a)*r*L := by
  have hb : b=1-a := by linarith
  subst b
  simp [diagonalBridgeGreen, vertexGreen]
  ring

/-- Adjunction reverses the log-Green weight in the bridge comparison model. -/
def adjunctionLogWeight (a b L x : ℝ) : ℝ := b^2*L-(b-a)*x

theorem adjunction_of_diagonal_bridge (a b L x : ℝ)
    (hab : a+b=1) (hL : L ≠ 0) :
    -diagonalBridgeGreen a b L (x/L)=adjunctionLogWeight a b L x := by
  rw [diagonal_bridge_green_affine a b L (x/L) hab]
  simp [adjunctionLogWeight]
  field_simp
  ring

theorem adjunction_coordinate_consistency (a b L x : ℝ) (hab : a+b=1) :
    adjunctionLogWeight a b L x = adjunctionLogWeight b a L (L-x) := by
  have hb : b=1-a := by linarith
  subst b
  simp [adjunctionLogWeight]
  ring

theorem adjunction_left_endpoint (a b L : ℝ) :
    adjunctionLogWeight a b L 0=b^2*L := by
  simp [adjunctionLogWeight]

theorem adjunction_right_endpoint (a b L : ℝ) (hab : a+b=1) :
    adjunctionLogWeight a b L L=a^2*L := by
  rw [adjunction_coordinate_consistency a b L L hab]
  simp [adjunctionLogWeight]

def residualSquaredWeight (a b L x : ℝ) : ℝ :=
  Real.exp (2*adjunctionLogWeight a b L x)

theorem residual_squared_weight_factor (a b L x : ℝ) :
    residualSquaredWeight a b L x =
      Real.exp (2*b^2*L)*Real.exp (-2*(b-a)*x) := by
  rw [residualSquaredWeight, adjunctionLogWeight, ← Real.exp_add]
  congr 1
  ring

/-- A bounded log-comparison error gives explicit two-sided squared metric
bounds. The comparison error bound remains a hypothesis, not a curve theorem. -/
theorem bounded_log_error_squared (w e C : ℝ) (he : |e| ≤ C) :
    Real.exp (-2*C)*Real.exp (2*w) ≤ Real.exp (2*(w+e)) ∧
      Real.exp (2*(w+e)) ≤ Real.exp (2*C)*Real.exp (2*w) := by
  rw [abs_le] at he
  constructor
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith

theorem bounded_residual_error (a b L x e C : ℝ) (he : |e| ≤ C) :
    Real.exp (-2*C)*residualSquaredWeight a b L x ≤
        Real.exp (2*(adjunctionLogWeight a b L x+e)) ∧
    Real.exp (2*(adjunctionLogWeight a b L x+e)) ≤
        Real.exp (2*C)*residualSquaredWeight a b L x :=
  bounded_log_error_squared _ e C he

theorem normalized_genus_masses (p q : ℝ) (hpq : p+q ≠ 0) :
    p/(p+q)+q/(p+q)=1 := by
  field_simp

theorem genus_adjunction_log_weight (p q L x : ℝ) :
    adjunctionLogWeight (p/(p+q)) (q/(p+q)) L x =
      q^2/(p+q)^2*L-(q-p)/(p+q)*x := by
  simp only [adjunctionLogWeight]
  rw [div_pow, sub_div]

theorem genus_three_vertex_green (L : ℝ) :
    vertexGreen (1/3) (2/3) L =
      !![-(4/9)*L, (2/9)*L; (2/9)*L, -(1/9)*L] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [vertexGreen]

theorem genus_three_adjunction (L x : ℝ) :
    adjunctionLogWeight (1/3) (2/3) L x = (4/9)*L-x/3 := by
  simp [adjunctionLogWeight]
  ring

theorem genus_three_squared_weight (L x : ℝ) :
    residualSquaredWeight (1/3) (2/3) L x =
      Real.exp ((8/9)*L-(2/3)*x) := by
  rw [residualSquaredWeight, genus_three_adjunction]
  congr 1
  ring

end ArithCoh.Parshin.PrymArakelovSeparating
