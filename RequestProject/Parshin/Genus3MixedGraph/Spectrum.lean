import RequestProject.Parshin.Genus3MixedGraph.GreenSolver

/-! Actual invariant Laplacian blocks. The two odd uniform eigenvalues are
left as the spectrum of a two by two block; no eigenvalue ansatz is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph

def evenA (a : Fin 4 → ℝ) : Vertex → ℝ
  | Sum.inl (_,u) => a u
  | Sum.inr _ => 0
def oddA (a : Fin 4 → ℝ) : Vertex → ℝ
  | Sum.inl (s,u) => parity s 0*a u
  | Sum.inr _ => 0
def traceB (b : Fin 2 → Fin 8 → ℝ) : Vertex → ℝ
  | Sum.inl _ => 0
  | Sum.inr (s,v) => b s v
def uniformOdd (a b : ℝ) : Vertex → ℝ
  | Sum.inl (s,_) => parity s 0*a
  | Sum.inr (s,_) => parity s 0*b
def uniformEven : Vertex → ℝ
  | Sum.inl _ => -2
  | Sum.inr _ => 1

theorem evenA_eigen {x y : ℝ} (hx : x≠0) (a : Fin 4 → ℝ)
    (ha : ∑ u, a u=0) :
    lap x y (evenA a) = fun v => (8/y)*evenA a v := by
  funext v
  cases v with
  | inl su =>
    obtain ⟨s,u⟩:=su
    rw [lap_A x y hx]
    simp [evenA]
    ring
  | inr sv =>
    obtain ⟨s,v⟩:=sv
    rw [lap_B]
    simp [evenA,ha]

theorem oddA_eigen {x y : ℝ} (hx : x≠0) (a : Fin 4 → ℝ)
    (ha : ∑ u, a u=0) :
    lap x y (oddA a) = fun v => (8/y+32/x)*oddA a v := by
  funext v
  cases v with
  | inl su =>
    obtain ⟨s,u⟩:=su
    rw [lap_A x y hx]
    fin_cases s <;> simp [oddA,parity,flip] <;> ring
  | inr sv =>
    obtain ⟨s,v⟩:=sv
    rw [lap_B]
    simp [oddA,←Finset.mul_sum,ha]

theorem traceB_eigen {x y : ℝ} (hx : x≠0) (b : Fin 2 → Fin 8 → ℝ)
    (hb : ∀ s, ∑ v, b s v=0) :
    lap x y (traceB b) = fun v => (4/y)*traceB b v := by
  funext v
  cases v with
  | inl su =>
    obtain ⟨s,u⟩:=su
    rw [lap_A x y hx]
    simp [traceB,hb]
  | inr sv =>
    obtain ⟨s,v⟩:=sv
    rw [lap_B]
    simp [traceB]
    ring

theorem uniformEven_eigen {x y : ℝ} (hx : x≠0) :
    lap x y uniformEven = fun v => (12/y)*uniformEven v := by
  funext v
  cases v with
  | inl su =>
    obtain ⟨s,u⟩:=su
    rw [lap_A x y hx]
    norm_num [uniformEven] <;> ring
  | inr sv =>
    obtain ⟨s,v⟩:=sv
    rw [lap_B]
    norm_num [uniformEven] <;> ring

theorem uniformOdd_block {x y : ℝ} (hx : x≠0) (a b : ℝ) :
    lap x y (uniformOdd a b) =
      uniformOdd ((8/y+32/x)*a-(8/y)*b) (-(4/y)*a+(4/y)*b) := by
  funext v
  cases v with
  | inl su =>
    obtain ⟨s,u⟩:=su
    rw [lap_A x y hx]
    fin_cases s <;> norm_num [uniformOdd,parity,flip] <;> ring
  | inr sv =>
    obtain ⟨s,v⟩:=sv
    rw [lap_B]
    fin_cases s <;> norm_num [uniformOdd,parity] <;> ring

theorem uniformOdd_determinant {x y : ℝ} (hx : x≠0) (hy : y≠0) :
    (8/y+32/x)*(4/y)-(-8/y)*(-4/y)=128/(x*y) := by
  field_simp [hx,hy]
  ring

theorem constant_kernel {x y : ℝ} (hx : x≠0) (c : ℝ) :
    lap x y (fun _ => c) = fun _ => 0 := by
  funext v
  cases v with
  | inl su =>
    obtain ⟨s,u⟩:=su
    rw [lap_A x y hx]
    norm_num
  | inr sv =>
    obtain ⟨s,v⟩:=sv
    rw [lap_B]
    norm_num

end ArithCoh.Parshin.Genus3MixedGraph
