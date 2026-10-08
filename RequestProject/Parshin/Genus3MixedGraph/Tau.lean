import RequestProject.Parshin.Genus3MixedGraph.Theta
import RequestProject.Parshin.PrymTripodGreen.EdgeIntegral

/-! The edge-interpolation energy is evaluated from the solved actual
network resistance. Its value is independent of every reference vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph
open Envelope PrymCommonCover

def tau (x y : ℝ) (p : Vertex) : ℝ :=
  (1/4)*∑ e : Edge,
    ((resistance x y (src e) p - resistance x y (dst e) p)^2 / lengths x y e +
      lengths x y e / 3 * (1-resistance x y (src e) (dst e)/lengths x y e)^2)

theorem diagonal_energy (x y : ℝ) :
    potentialEnergy src dst (lengths x y) (diagonal x y) =
      64*(diagA x y-diagB x y)^2/y := by
  simp [potentialEnergy, gradient, diagonal, src, dst, lengths,
    Fintype.sum_sum_type, Fintype.sum_prod_type, green_diagA, green_diagB]
  ring

theorem diagonal_green_pairing {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    (∑ e : Edge, gradient src dst (diagonal x y) e *
        current src dst (lengths x y) (fun v => green x y v p) e) =
      diagonal x y p - (∑ v : Vertex, diagonal x y v)/24 := by
  rw [summation_by_parts]
  change (∑ v : Vertex, diagonal x y v * lap x y (fun w => green x y w p) v) = _
  simp_rw [green_poisson hx hy]
  simp only [vertexCharge, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul]
  ring

theorem green_column_energy {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    potentialEnergy src dst (lengths x y) (fun v => green x y v p) = diagonal x y p := by
  rw [laplacian_energy src dst (lengths x y) (fun e => (lengths_pos hx hy e).ne')]
  change (∑ v : Vertex, green x y v p * lap x y (fun w => green x y w p) v) = _
  simp_rw [green_poisson hx hy]
  simp only [vertexCharge, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul]
  rw [green_sum]
  unfold diagonal
  ring

/-- Discrete integration by parts cancels every reference-dependent term.
This does not assume a resistance gradient or a tau value. -/
theorem resistance_gradient_energy {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    potentialEnergy src dst (lengths x y) (fun v => resistance x y v p) =
      potentialEnergy src dst (lengths x y) (diagonal x y) +
        (1/6)*(∑ v : Vertex, diagonal x y v) := by
  have hg (e : Edge) :
      gradient src dst (fun v => resistance x y v p) e =
        gradient src dst (diagonal x y) e -
          2*gradient src dst (fun v => green x y v p) e := by
    unfold gradient resistance diagonal
    ring
  calc
    _ = potentialEnergy src dst (lengths x y) (diagonal x y) -
          4*(∑ e : Edge, gradient src dst (diagonal x y) e *
            current src dst (lengths x y) (fun v => green x y v p) e) +
          4*potentialEnergy src dst (lengths x y) (fun v => green x y v p) := by
      unfold potentialEnergy current
      simp_rw [hg]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = _ := by
      rw [diagonal_green_pairing hx hy, green_column_energy hx hy]
      ring

theorem edge_cycle_sum {x y : ℝ} (hd : x+4*y ≠ 0) :
    (∑ e : Edge, lengths x y e/3 *
      (1-resistance x y (src e) (dst e)/lengths x y e)^2) =
      (16*x/3)*(1-loopResistance x y/(x/2))^2 +
        (64*y/3)*(1-bridgeResistance x y/y)^2 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, src, dst, lengths]
  simp_rw [resistance_loop hd, resistance_bridge hd]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

def tauDiagonalExpression (x y : ℝ) : ℝ :=
  (diagA x y+2*diagB x y)/3 + 16*(diagA x y-diagB x y)^2/y +
    (1/12)*(16*x*(1-loopResistance x y/(x/2))^2 +
      64*y*(1-bridgeResistance x y/y)^2)

theorem tau_from_diagonals {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    tau x y p = tauDiagonalExpression x y := by
  have hd : x+4*y ≠ 0 := by positivity
  unfold tau
  rw [Finset.sum_add_distrib]
  change (1/4)*(potentialEnergy src dst (lengths x y)
      (fun v => resistance x y v p) + _) = _
  rw [resistance_gradient_energy hx hy, diagonal_energy, diagonal_sum, edge_cycle_sum hd]
  unfold tauDiagonalExpression
  ring

def tauClosed (x y : ℝ) : ℝ := (241*x^2+1312*x*y+2568*y^2)/(192*(x+4*y))

theorem tau_closed {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    tau x y p = tauClosed x y := by
  rw [tau_from_diagonals hx hy]
  unfold tauDiagonalExpression diagA diagB loopResistance bridgeResistance tauClosed
  have hd : x+4*y ≠ 0 := by positivity
  generalize hD : x+4*y = d at *
  field_simp [hx.ne',hy.ne',hd]
  rw [← hD]
  ring

theorem tau_reference_independent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p q : Vertex) :
    tau x y p = tau x y q := by rw [tau_closed hx hy, tau_closed hx hy]

/-- The displayed edge summand is the actual integral of the derivative
of the standard resistance interpolation polynomial. Its realization as
continuous metric-graph resistance remains a geometric interpretation. -/
theorem tau_edge_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Vertex) :
    tau x y p = (1/4)*∑ e : Edge,
      (∫ t : ℝ in 0..lengths x y e,
        (deriv (PrymTripodGreen.edgeResistanceInterpolation
          (resistance x y (src e) p) (resistance x y (dst e) p)
          (lengths x y e) (resistance x y (src e) (dst e))) t)^2) := by
  simp_rw [PrymTripodGreen.edgeResistanceInterpolation_deriv_energy _ _ _ _
    (lengths_pos hx hy _)]
  unfold tau
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  ring

end ArithCoh.Parshin.Genus3MixedGraph
