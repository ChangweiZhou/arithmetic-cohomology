import RequestProject.Parshin.Genus3MixedGraph.GreenSolver

/-! Ordered canonical-weighted theta, summed over the actual 24 vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph

def weight (v : Vertex) : ℝ := canonicalWeight v
def diagonal (x y : ℝ) (v : Vertex) : ℝ := green x y v v
def theta (x y : ℝ) : ℝ :=
  ∑ v : Vertex, ∑ w : Vertex, weight v * weight w * resistance x y v w

theorem weight_sum : (∑ v : Vertex, weight v) = 256 := by
  norm_num [weight, canonicalWeight, Fintype.sum_sum_type, Fintype.sum_prod_type]

theorem diagonal_sum (x y : ℝ) :
    (∑ v : Vertex, diagonal x y v) = 8*diagA x y + 16*diagB x y := by
  simp [diagonal, Fintype.sum_sum_type, Fintype.sum_prod_type, green_diagA, green_diagB] <;> ring

theorem weighted_diagonal_sum (x y : ℝ) :
    (∑ v : Vertex, weight v * diagonal x y v) = 192*diagA x y + 64*diagB x y := by
  simp [diagonal, weight, canonicalWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, green_diagA, green_diagB]
  ring

def weightedResponse (x y : ℝ) (w : Vertex) : ℝ :=
  ∑ v : Vertex, weight v * green x y v w

theorem weightedResponse_A (x y : ℝ) (a : AIndex) :
    weightedResponse x y (Sum.inl a) = 10*y/9 := by
  rcases a with ⟨t,u⟩
  unfold weightedResponse
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, weight, canonicalWeight,
    Nat.cast_ofNat, green, ← Finset.mul_sum]
  simp_rw [sum_gaa, sum_gabB]
  fin_cases t <;> norm_num [Fin.sum_univ_two, parity] <;> ring

theorem weightedResponse_B (x y : ℝ) (b : BIndex) :
    weightedResponse x y (Sum.inr b) = -5*y/9 := by
  rcases b with ⟨t,u⟩
  unfold weightedResponse
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, weight, canonicalWeight,
    Nat.cast_ofNat, green, ← Finset.mul_sum]
  simp_rw [sum_gabA, sum_gbb]
  fin_cases t <;> norm_num [Fin.sum_univ_two, parity] <;> ring

theorem weighted_green_pairing (x y : ℝ) :
    (∑ v : Vertex, ∑ w : Vertex, weight v * weight w * green x y v w) =
      (1600/9)*y := by
  have hr (v : Vertex) :
      (∑ w : Vertex, weight v * weight w * green x y v w) =
        weight v * weightedResponse x y v := by
    unfold weightedResponse
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [green_symmetric x y w v]
    ring
  simp_rw [hr]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, weight, canonicalWeight,
    weightedResponse_A, weightedResponse_B]
  ring

theorem theta_from_diagonals (x y : ℝ) :
    theta x y = 512*(192*diagA x y + 64*diagB x y) - (3200/9)*y := by
  have he (v w : Vertex) :
      weight v * weight w * resistance x y v w =
        (weight v * diagonal x y v)*weight w +
        weight v*(weight w * diagonal x y w) -
        2*(weight v * weight w * green x y v w) := by
    unfold resistance diagonal
    ring
  unfold theta
  simp_rw [he]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [weight_sum, weighted_diagonal_sum]
  rw [weighted_green_pairing]
  ring

def thetaClosed (x y : ℝ) : ℝ := 128*(4*x^2+151*x*y+396*y^2)/(x+4*y)

theorem theta_closed {x y : ℝ} (hd : x+4*y ≠ 0) : theta x y = thetaClosed x y := by
  rw [theta_from_diagonals]
  unfold diagA diagB thetaClosed
  generalize hD : x+4*y = d at *
  field_simp [hd]
  rw [← hD]
  ring

end ArithCoh.Parshin.Genus3MixedGraph
