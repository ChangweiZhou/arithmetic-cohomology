import RequestProject.Parshin.Genus3MixedGraph.Network

/-! Counting-measure Green coordinates for the actual mixed network.
The kernel is explicit; its Poisson equation is verified in GreenSolver. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph
open Envelope PrymCommonCover

def flip (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0
def parity (s t : Fin 2) : ℝ := if s = t then 1 else -1
def kronecker {n : ℕ} (u v : Fin n) : ℝ := if u = v then 1 else 0

theorem parity_flip (s t : Fin 2) : parity (flip s) t = -parity s t := by
  fin_cases s <;> fin_cases t <;> norm_num [flip, parity]

theorem parity_sum (t : Fin 2) : (∑ s : Fin 2, parity s t) = 0 := by
  fin_cases t <;> norm_num [parity, Fin.sum_univ_two]

theorem kronecker_sum {n : ℕ} (v : Fin n) : (∑ u : Fin n, kronecker u v) = 1 := by
  simp [kronecker]

def gaa (x y : ℝ) (s t : Fin 2) (u v : Fin 4) : ℝ :=
  y/144 + x/256*parity s t +
    (y/16 + x*y/(16*(x+4*y))*parity s t)*(kronecker u v - 1/4)

def gab (x y : ℝ) (s t : Fin 2) : ℝ := -y/288 + x/256*parity s t

def gbb (x y : ℝ) (s t : Fin 2) (u v : Fin 8) : ℝ :=
  y/576 + (x/256+y/64)*parity s t +
    y/4*(if s=t then kronecker u v - 1/8 else 0)

def green (x y : ℝ) : Vertex → Vertex → ℝ
  | Sum.inl (s,u), Sum.inl (t,v) => gaa x y s t u v
  | Sum.inl (s,_), Sum.inr (t,_) => gab x y s t
  | Sum.inr (s,_), Sum.inl (t,_) => gab x y s t
  | Sum.inr (s,u), Sum.inr (t,v) => gbb x y s t u v

theorem green_symmetric (x y : ℝ) (v w : Vertex) : green x y v w = green x y w v := by
  cases v <;> cases w <;> simp [green, gaa, gab, gbb, parity, kronecker, eq_comm]

def diagA (x y : ℝ) : ℝ := x/256 + 31*y/576 + 3*x*y/(64*(x+4*y))
def diagB (x y : ℝ) : ℝ := x/256 + 17*y/72

theorem green_diagA (x y : ℝ) (a : AIndex) :
    green x y (Sum.inl a) (Sum.inl a) = diagA x y := by
  by_cases hd : x+4*y=0
  · simp [green, gaa, parity, kronecker, diagA, hd]
    ring
  · simp [green, gaa, parity, kronecker, diagA]
    field_simp [hd]
    ring

theorem green_diagB (x y : ℝ) (b : BIndex) :
    green x y (Sum.inr b) (Sum.inr b) = diagB x y := by
  simp [green, gbb, parity, kronecker, diagB]
  ring

theorem sum_gaa (x y : ℝ) (s t : Fin 2) (v : Fin 4) :
    (∑ u : Fin 4, gaa x y s t u v) = y/36 + x/64*parity s t := by
  simp only [gaa, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, kronecker_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem sum_gabA (x y : ℝ) (s t : Fin 2) :
    (∑ _u : Fin 4, gab x y s t) = -y/72 + x/64*parity s t := by
  simp [gab]
  ring

theorem sum_gabB (x y : ℝ) (s t : Fin 2) :
    (∑ _u : Fin 8, gab x y s t) = -y/36 + x/32*parity s t := by
  simp [gab]
  ring

theorem sum_gbb (x y : ℝ) (s t : Fin 2) (v : Fin 8) :
    (∑ u : Fin 8, gbb x y s t u v) = y/72 + (x/32+y/8)*parity s t := by
  by_cases h : s=t <;>
    simp only [gbb, h, if_true, if_false, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, kronecker_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] <;> ring

/-- Zero total counting-measure mass, as required of an orthogonal Green
kernel; neither this normalization nor a solved equation is an input. -/
theorem green_sum (x y : ℝ) (w : Vertex) : (∑ v : Vertex, green x y v w) = 0 := by
  cases w with
  | inl a =>
      rcases a with ⟨t,u⟩
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, green]
      simp_rw [sum_gaa, sum_gabB]
      fin_cases t <;> norm_num [Fin.sum_univ_two, parity] <;> ring
  | inr b =>
      rcases b with ⟨t,u⟩
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, green]
      simp_rw [sum_gabA, sum_gbb]
      fin_cases t <;> norm_num [Fin.sum_univ_two, parity] <;> ring

end ArithCoh.Parshin.Genus3MixedGraph
