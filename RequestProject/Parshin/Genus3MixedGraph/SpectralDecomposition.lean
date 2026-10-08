import RequestProject.Parshin.Genus3MixedGraph.Spectrum

/-! Explicit decomposition of every vertex function into the invariant
blocks and positivity of the normalized odd block. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph

def meanA (f : Vertex → ℝ) (s : Fin 2) : ℝ := (∑ u : Fin 4, f (Sum.inl (s,u)))/4
def meanB (f : Vertex → ℝ) (s : Fin 2) : ℝ := (∑ v : Fin 8, f (Sum.inr (s,v)))/8
def evenTrace (f : Vertex → ℝ) (u : Fin 4) : ℝ :=
  (f (Sum.inl (0,u))-meanA f 0+f (Sum.inl (1,u))-meanA f 1)/2
def oddTrace (f : Vertex → ℝ) (u : Fin 4) : ℝ :=
  (f (Sum.inl (0,u))-meanA f 0-f (Sum.inl (1,u))+meanA f 1)/2
def bTrace (f : Vertex → ℝ) (s : Fin 2) (v : Fin 8) : ℝ :=
  f (Sum.inr (s,v))-meanB f s

theorem evenTrace_sum (f : Vertex → ℝ) : (∑ u, evenTrace f u)=0 := by
  unfold evenTrace
  simp only [←Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold meanA
  ring
theorem oddTrace_sum (f : Vertex → ℝ) : (∑ u, oddTrace f u)=0 := by
  unfold oddTrace
  simp only [←Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold meanA
  ring
theorem bTrace_sum (f : Vertex → ℝ) (s : Fin 2) : (∑ v, bTrace f s v)=0 := by
  simp [bTrace,meanB,Finset.sum_sub_distrib]
  ring

def constantCoordinate (f : Vertex → ℝ) : ℝ :=
  ((meanA f 0+meanA f 1)/2+2*((meanB f 0+meanB f 1)/2))/3
def evenCoordinate (f : Vertex → ℝ) : ℝ :=
  ((meanB f 0+meanB f 1)/2-(meanA f 0+meanA f 1)/2)/3

theorem vertex_function_decomposition (f : Vertex → ℝ) (v : Vertex) :
    f v = evenA (evenTrace f) v + oddA (oddTrace f) v + traceB (bTrace f) v +
      constantCoordinate f + evenCoordinate f*uniformEven v +
      uniformOdd ((meanA f 0-meanA f 1)/2) ((meanB f 0-meanB f 1)/2) v := by
  cases v with
  | inl su =>
    obtain ⟨s,u⟩:=su
    fin_cases s <;>
      simp [evenA,oddA,traceB,uniformEven,uniformOdd,parity,evenTrace,oddTrace,
        constantCoordinate,evenCoordinate] <;> ring
  | inr sv =>
    obtain ⟨s,v⟩:=sv
    fin_cases s <;>
      simp [evenA,oddA,traceB,uniformEven,uniformOdd,parity,bTrace,
        constantCoordinate,evenCoordinate] <;> ring

/-- In orthonormal uniform coordinates the odd block's quadratic form is
this sum of two positive weighted squares. -/
theorem normalized_odd_positive {x y : ℝ} (hx : 0<x) (hy : 0<y)
    (a b : ℝ) (hab : a≠0 ∨ b≠0) :
    0 < (32/x)*a^2+(Real.sqrt 8*a-2*b)^2/y := by
  by_cases ha : a=0
  · rcases hab with hn|hb
    · exact False.elim (hn ha)
    · simp only [ha,mul_zero,zero_pow (by decide : 2≠0),sub_eq_neg_add,zero_add]
      have hs : 0<(-2*b)^2 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hb)
      convert div_pos hs hy using 1 <;> ring
  · apply add_pos_of_pos_of_nonneg
    · exact mul_pos (div_pos (by norm_num) hx) (sq_pos_of_ne_zero ha)
    · exact div_nonneg (sq_nonneg _) hy.le

end ArithCoh.Parshin.Genus3MixedGraph
