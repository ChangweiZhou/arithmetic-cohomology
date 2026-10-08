import RequestProject.Parshin.Genus3MixedGraph.GreenCoordinates

/-! Verification of the explicit counting-measure Green kernel against the
actual incidence Laplacian. This constructs every unit-current solution. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph
open Envelope PrymCommonCover

theorem lap_A (x y : ℝ) (hx : x ≠ 0) (f : Vertex → ℝ) (s : Fin 2) (u : Fin 4) :
    lap x y f (Sum.inl (s,u)) =
      (8*f (Sum.inl (s,u)) - ∑ v : Fin 8, f (Sum.inr (s,v)))/y +
      16/x*(f (Sum.inl (s,u)) - f (Sum.inl (flip s,u))) := by
  fin_cases s <;>
    simp [lap, laplacian, divergence, current, gradient, src, dst, lengths,
      Fintype.sum_sum_type, Fintype.sum_prod_type, flip, eq_comm, ← Prod.ext_iff,
      Finset.sum_sub_distrib, ← Finset.sum_div] <;>
    field_simp [hx] <;> ring

theorem lap_B (x y : ℝ) (f : Vertex → ℝ) (s : Fin 2) (u : Fin 8) :
    lap x y f (Sum.inr (s,u)) =
      (4*f (Sum.inr (s,u)) - ∑ v : Fin 4, f (Sum.inl (s,v)))/y := by
  fin_cases s <;> simp [lap, laplacian, divergence, current, gradient, src, dst, lengths,
    Fintype.sum_sum_type, Fintype.sum_prod_type, eq_comm, ← Prod.ext_iff,
    Finset.sum_sub_distrib, ← Finset.sum_div]
  <;> ring

theorem lap_sub (x y : ℝ) (f g : Vertex → ℝ) (v : Vertex) :
    lap x y (fun w => f w-g w) v = lap x y f v - lap x y g v := by
  have hc : current src dst (lengths x y) (fun w => f w-g w) =
      fun e => current src dst (lengths x y) f e - current src dst (lengths x y) g e := by
    funext e
    unfold current gradient
    ring
  unfold lap laplacian
  rw [hc, divergence_sub]

/-- The solved equation is obtained from the network's actual 96 oriented
edges. The subtraction 1/24 is counting-measure normalization. -/
theorem green_poisson {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p v : Vertex) :
    lap x y (fun w => green x y w p) v = vertexCharge p v - 1/24 := by
  have hd : x+4*y ≠ 0 := by positivity
  cases v with
  | inl a =>
      rcases a with ⟨s,u⟩
      rw [lap_A x y hx.ne']
      cases p with
      | inl b =>
          rcases b with ⟨t,j⟩
          simp only [green]
          rw [sum_gabB]
          fin_cases s <;> fin_cases t <;> by_cases h : u=j <;>
            simp [gaa, gab, flip, parity, kronecker, vertexCharge, h, Prod.ext_iff] <;>
            field_simp [hx.ne',hy.ne',hd] <;> ring
      | inr b =>
          rcases b with ⟨t,j⟩
          simp only [green]
          rw [sum_gbb]
          fin_cases s <;> fin_cases t <;>
            simp [gab, flip, parity, vertexCharge] <;>
            field_simp [hx.ne',hy.ne',hd] <;> ring
  | inr a =>
      rcases a with ⟨s,u⟩
      rw [lap_B]
      cases p with
      | inl b =>
          rcases b with ⟨t,j⟩
          simp only [green]
          rw [sum_gaa]
          fin_cases s <;> fin_cases t <;>
            simp [gab, parity, vertexCharge] <;>
            field_simp [hy.ne'] <;> ring
      | inr b =>
          rcases b with ⟨t,j⟩
          simp only [green]
          rw [sum_gabA]
          fin_cases s <;> fin_cases t <;> by_cases h : u=j <;>
            simp [gbb, parity, kronecker, vertexCharge, h, Prod.ext_iff] <;>
            field_simp [hy.ne'] <;> ring

def pairPotential (x y : ℝ) (p q : Vertex) : Vertex → ℝ :=
  fun v => green x y v p - green x y v q

theorem pairPotential_poisson {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p q v : Vertex) :
    lap x y (pairPotential x y p q) v = vertexCharge p v - vertexCharge q v := by
  unfold pairPotential
  rw [lap_sub, green_poisson hx hy, green_poisson hx hy]
  ring

def unitPoisson (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    UnitPoissonSystem src dst (lengths x y) where
  potential := pairPotential x y
  poisson := pairPotential_poisson hx hy

def resistance (x y : ℝ) (p q : Vertex) : ℝ :=
  green x y p p + green x y q q - 2*green x y p q

/-- The kernel resistance is the actual minimum-energy unit-current
resistance, by the repository's proved electrical variational principle. -/
theorem resistance_eq_actual {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p q : Vertex) :
    (unitPoisson x y hx hy).resistance p q = resistance x y p q := by
  rw [UnitPoissonSystem.resistance_eq_voltage_difference (hℓ := lengths_pos hx hy)]
  change pairPotential x y p q p - pairPotential x y p q q = _
  unfold pairPotential
  rw [green_symmetric x y q p]
  unfold resistance
  ring

theorem resistance_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p q : Vertex) :
    0 ≤ resistance x y p q := by
  rw [← resistance_eq_actual hx hy]
  exact (unitPoisson x y hx hy).resistance_nonnegative (lengths_pos hx hy) p q

def loopResistance (x y : ℝ) : ℝ := x*(x+16*y)/(64*(x+4*y))
def bridgeResistance (x y : ℝ) : ℝ := y*(11*x+38*y)/(32*(x+4*y))

theorem resistance_loop {x y : ℝ} (hd : x+4*y ≠ 0) (u : Fin 4) :
    resistance x y (Sum.inl (0,u)) (Sum.inl (1,u)) = loopResistance x y := by
  rw [resistance, green_diagA, green_diagA]
  simp only [green, gaa, parity, kronecker, if_true,
    show ¬(0 : Fin 2)=1 by decide, if_false]
  unfold diagA loopResistance
  generalize hD : x+4*y = d at *
  field_simp [hd]
  rw [← hD]
  ring

theorem resistance_bridge {x y : ℝ} (hd : x+4*y ≠ 0)
    (s : Fin 2) (u : Fin 4) (v : Fin 8) :
    resistance x y (Sum.inl (s,u)) (Sum.inr (s,v)) = bridgeResistance x y := by
  rw [resistance, green_diagA, green_diagB]
  simp only [green, gab, parity, if_true]
  unfold diagA diagB bridgeResistance
  generalize hD : x+4*y = d at *
  field_simp [hd]
  rw [← hD]
  ring

end ArithCoh.Parshin.Genus3MixedGraph
