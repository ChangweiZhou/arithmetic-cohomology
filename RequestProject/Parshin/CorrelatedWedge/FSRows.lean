import RequestProject.Parshin.CorrelatedWedge.Limits

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.CorrelatedWedge
open Filter
open scoped Topology

def rowSquare (x l b : ℂ) : ℝ := 1+‖x‖^2+‖l*b‖^2
lemma rowSquare_pos (x l b : ℂ) : 0<rowSquare x l b := by
  unfold rowSquare
  nlinarith [sq_nonneg ‖x‖,sq_nonneg ‖l*b‖]

def fs1 (r : ℂ) (X : Fin 12→ℂ) (l : ℂ) : Matrix (Fin 12) (Fin 3) ℂ :=
  fun i j => (![1,X i,gridB r i] j)/((Real.sqrt (rowSquare (X i) l (gridB r i)):ℝ):ℂ)
def fs2 (r : ℂ) (X : Fin 12→ℂ) (l : ℂ) : Matrix (Fin 12) (Fin 6) ℂ :=
  fun i j => (![1,X i,(X i)^2,gridB r i,gridB r i*X i,(gridB r i)^2] j)/
    ((rowSquare (X i) l (gridB r i):ℝ):ℂ)

lemma continuous_fs1 (r : ℂ) : Continuous (fun (p : (Fin 12 → ℂ) × ℂ) => fs1 r p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold fs1
  apply Continuous.div
  · fin_cases j <;> simp <;> fun_prop
  · unfold rowSquare
    fun_prop
  · intro p
    exact_mod_cast (Real.sqrt_pos.mpr (rowSquare_pos _ _ _)).ne'
lemma continuous_fs2 (r : ℂ) : Continuous (fun (p : (Fin 12 → ℂ) × ℂ) => fs2 r p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold fs2
  apply Continuous.div
  · fin_cases j <;> simp <;> fun_prop
  · unfold rowSquare
    fun_prop
  · intro p
    exact_mod_cast (rowSquare_pos _ _ _).ne'

lemma norm_gridX (i : Fin 12) : ‖gridX i‖=1 := by
  fin_cases i <;> simp [gridX]
lemma fs1_limit_matrix (r q : ℂ) (hq : ‖q‖=1) :
    fs1 r (fun i => q*gridX i) 0=limit1 r q := by
  ext i j
  have hn : rowSquare (q*gridX i) 0 (gridB r i)=2 := by
    norm_num [rowSquare,norm_mul,hq,norm_gridX]
  fin_cases j <;> simp [fs1,hn,limit1,grid1,rotate1,Matrix.mul_diagonal,
    Matrix.diagonal_apply,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
lemma fs2_limit_matrix (r q : ℂ) (hq : ‖q‖=1) :
    fs2 r (fun i => q*gridX i) 0=limit2 r q := by
  ext i j
  have hn : rowSquare (q*gridX i) 0 (gridB r i)=2 := by
    norm_num [rowSquare,norm_mul,hq,norm_gridX]
  fin_cases j <;> simp [fs2,hn,limit2,grid2,rotate2,Matrix.mul_diagonal,
    Matrix.diagonal_apply,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

/-- A genuine row-formula producer: convergence of roots and lambda implies
convergence of both normalized evaluation matrices. Root continuation remains open. -/
theorem fs_row_limits {ι : Type*} {F : Filter ι} (r q : ℂ) (hq : ‖q‖=1)
    (X : ι→Fin 12→ℂ) (l : ι→ℂ)
    (hX : Tendsto X F (𝓝 (fun i => q*gridX i))) (hl : Tendsto l F (𝓝 0)) :
    Tendsto (fun t => fs1 r (X t) (l t)) F (𝓝 (limit1 r q)) ∧
    Tendsto (fun t => fs2 r (X t) (l t)) F (𝓝 (limit2 r q)) := by
  have hp := hX.prodMk_nhds hl
  constructor
  · simpa only [fs1_limit_matrix r q hq] using (continuous_fs1 r).continuousAt.tendsto.comp hp
  · simpa only [fs2_limit_matrix r q hq] using (continuous_fs2 r).continuousAt.tendsto.comp hp
theorem correlated_fs_limit {ι : Type*} {F : Filter ι} (r q : ℂ)
    (hr : r^2-r+1=0) (hc : star r=1-r) (hq : ‖q‖=1)
    (X : ι→Fin 12→ℂ) (l : ι→ℂ) (hn : ∀ i, l i ≠ 0)
    (hX : Tendsto X F (𝓝 (fun i => q*gridX i))) (hl : Tendsto l F (𝓝 0)) :
    Tendsto (fun t => correlatedCost (fs1 r (X t) (l t)*canonicalScale (l t))
      (fs2 r (X t) (l t)*quadraticScale (l t))) F (𝓝 (1/1728)) := by
  have h := fs_row_limits r q hq X l hX hl
  exact correlated_limit _ _ l hn r q hr hc hq h.1 h.2
end ArithCoh.Parshin.CorrelatedWedge
