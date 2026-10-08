import RequestProject.Parshin.Genus3MixedGraph.Results

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.Genus3MixedGraph

/-- The bridge boundary determines the best uniform coefficient on the open
mixed cone. The counterexample for a larger coefficient has positive x,y. -/
theorem defect_uniform_bound_iff (p : Vertex) (c : ℝ) :
    (∀ x y : ℝ, 0<x → 0<y → defect x y p ≤ -c*(x+y)) ↔ c≤1904/43 := by
  constructor
  · intro h
    by_contra hn
    have hc : 0<c-1904/43 := by linarith
    let a : ℝ := |2376/43-c|+1
    have ha : 0<a := by dsimp [a]; positivity
    let x : ℝ := (c-1904/43)/(2*a)
    have hx : 0<x := by dsimp [x]; positivity
    have hscale : 2*a*x=c-1904/43 := by
      dsimp [x]
      field_simp
    have hupper:=h x 1 hx (by norm_num)
    have hd : x+4*1≠0 := by positivity
    rw [defect_closed hx (by norm_num),defect_interaction hd] at hupper
    have hi : 0≤1520*x*1/(129*(x+4*1)) := by positivity
    have hab : 2376/43-c≤a := by
      dsimp [a]
      have := le_abs_self (2376/43-c)
      linarith
    have hprod := mul_le_mul_of_nonneg_right hab hx.le
    nlinarith
  · intro hc x y hx hy
    have hs:=defect_strict_upper hx hy p
    have hp:=mul_le_mul_of_nonneg_right hc (by positivity : 0≤x+y)
    linarith

end ArithCoh.Parshin.Genus3MixedGraph
