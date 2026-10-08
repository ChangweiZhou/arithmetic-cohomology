import RequestProject.Parshin.Genus3MixedGraph.Base

/-! Two actual polarized genus-three networks with the same bridge and
nonbridge masses and opposite signs of `(5δ-7ε)/12`. This disproves a
mass-only sign classification without assuming any universal graph bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.Genus3FromExamples
open Envelope PrymCommonCover

/-- The finite graph functional; no Quillen realization is asserted. -/
def graphCost (N B epsilon : ℝ) : ℝ := (5*(N+B)-7*epsilon)/12

theorem graphCost_decomposition (N B I : ℝ) :
    graphCost N B ((2/9)*N+(5/3)*B+I) =
      (31/108)*N-(5/9)*B-(7/12)*I := by
  unfold graphCost
  ring

/-- Algebraic consumer of the still unformalized universal residual bound.
This theorem does not prove that bound for arbitrary stable graphs. -/
theorem graphCost_bounds {N B I : ℝ} (hI : 0 ≤ I) (hIupper : I ≤ N/3) :
    (5/54)*N-(5/9)*B ≤ graphCost N B ((2/9)*N+(5/3)*B+I) ∧
    graphCost N B ((2/9)*N+(5/3)*B+I) ≤ (31/108)*N-(5/9)*B := by
  rw [graphCost_decomposition]
  constructor <;> linarith

theorem graphCost_positive {N B I : ℝ} (hIupper : I ≤ N/3) (hbridge : B < N/6) :
    0 < graphCost N B ((2/9)*N+(5/3)*B+I) := by
  rw [graphCost_decomposition]
  linarith

theorem graphCost_negative {N B I : ℝ} (hI : 0 ≤ I) (hbridge : (31/60)*N < B) :
    graphCost N B ((2/9)*N+(5/3)*B+I) < 0 := by
  rw [graphCost_decomposition]
  linarith

def dipoleSrc (_ : Fin 3) : Fin 3 := 0
def dipoleDst (e : Fin 3) : Fin 3 := if e=2 then 2 else 1
def dipoleLengths (x y : ℝ) (e : Fin 3) : ℝ := if e=2 then y else x
def dipoleGenus (v : Fin 3) : ℕ := if v=0 then 0 else 1
def dipoleWeight (v : Fin 3) : ℝ := if v=1 then 2 else 1
def dipoleValence (v : Fin 3) : ℕ :=
  ∑ e : Fin 3, ((if dipoleSrc e=v then 1 else 0) + (if dipoleDst e=v then 1 else 0))

theorem dipole_stable : ∀ v : Fin 3, 2*dipoleGenus v+dipoleValence v > 2 := by
  decide +kernel

theorem dipole_genus_three :
    Fintype.card (Fin 3)+1-Fintype.card (Fin 3) + ∑ v : Fin 3, dipoleGenus v = 3 := by
  decide +kernel

theorem dipoleWeight_canonical (v : Fin 3) :
    dipoleWeight v = 2*(dipoleGenus v : ℝ)-2+dipoleValence v := by
  have hv : ∀ v : Fin 3, dipoleValence v = if v=0 then 3 else if v=1 then 2 else 1 := by
    decide +kernel
  rw [hv]
  fin_cases v <;> norm_num [dipoleWeight, dipoleGenus, Fin.ext_iff]

def dipolePotential (x y : ℝ) (p q v : Fin 3) : ℝ :=
  if v=0 then 0 else
    (if v=1 then x/2 else y)*(vertexCharge p v-vertexCharge q v)

theorem dipolePotential_poisson {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (p q v : Fin 3) :
    laplacian dipoleSrc dipoleDst (dipoleLengths x y) (dipolePotential x y p q) v =
      vertexCharge p v-vertexCharge q v := by
  fin_cases p <;> fin_cases q <;> fin_cases v <;>
    simp only [laplacian, divergence, current, gradient, Fin.sum_univ_three] <;>
    norm_num [dipoleSrc, dipoleDst, dipoleLengths, dipolePotential, vertexCharge,
      Fin.ext_iff] <;>
    (try field_simp [hx.ne',hy.ne']) <;>
    first | exact hx.ne' | exact hy.ne' | ring

def dipolePoisson (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    UnitPoissonSystem dipoleSrc dipoleDst (dipoleLengths x y) where
  potential := dipolePotential x y
  poisson := dipolePotential_poisson hx hy

def dipoleResistance (x y : ℝ) (p q : Fin 3) : ℝ :=
  if p=q then 0 else
    if p=2 ∨ q=2 then (if p=1 ∨ q=1 then x/2+y else y) else x/2

theorem dipoleLengths_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (e : Fin 3) :
    0 < dipoleLengths x y e := by
  unfold dipoleLengths
  split_ifs <;> assumption

theorem dipoleResistance_actual {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p q : Fin 3) :
    (dipolePoisson x y hx hy).resistance p q = dipoleResistance x y p q := by
  rw [UnitPoissonSystem.resistance_eq_voltage_difference
    (hℓ := dipoleLengths_pos hx hy)]
  change dipolePotential x y p q p-dipolePotential x y p q q = _
  fin_cases p <;> fin_cases q <;> norm_num [dipolePotential, dipoleResistance, vertexCharge, Fin.isValue, Fin.ext_iff]
    <;> ring

def dipoleTheta (x y : ℝ) : ℝ :=
  ∑ p : Fin 3, ∑ q : Fin 3, dipoleWeight p*dipoleWeight q*dipoleResistance x y p q

def dipoleTau (x y : ℝ) (p : Fin 3) : ℝ :=
  (1/4)*∑ e : Fin 3,
    ((dipoleResistance x y (dipoleSrc e) p-dipoleResistance x y (dipoleDst e) p)^2/
      dipoleLengths x y e + dipoleLengths x y e/3*
      (1-dipoleResistance x y (dipoleSrc e) (dipoleDst e)/dipoleLengths x y e)^2)

theorem dipoleTheta_value (x y : ℝ) : dipoleTheta x y = 4*x+6*y := by
  simp only [dipoleTheta, Fin.sum_univ_three]
  norm_num [dipoleWeight, dipoleResistance, Fin.ext_iff]
  ring

theorem dipoleTau_value {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Fin 3) :
    dipoleTau x y p = x/6+y/4 := by
  fin_cases p <;>
    simp only [dipoleTau, Fin.sum_univ_three] <;>
    norm_num [dipoleTau, dipoleSrc, dipoleDst, dipoleLengths, dipoleResistance,
      Fin.ext_iff] <;> field_simp [hx.ne',hy.ne'] <;> ring

def dipoleEpsilon (x y : ℝ) (p : Fin 3) : ℝ :=
  (8/3)*dipoleTau x y p + dipoleTheta x y/6

theorem dipoleEpsilon_value {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Fin 3) :
    dipoleEpsilon x y p = (10/9)*x+(5/3)*y := by
  rw [dipoleEpsilon, dipoleTau_value hx hy, dipoleTheta_value]
  ring

theorem opposite_costs_same_mass :
    (5*(10+3)-7*Genus3MixedGraph.baseEpsilon 10 3 0)/12 = (65/54 : ℝ) ∧
    (5*(2*5+3)-7*dipoleEpsilon 5 3 0)/12 = (-20/27 : ℝ) := by
  rw [Genus3MixedGraph.baseEpsilon_value (by norm_num) (by norm_num),
    dipoleEpsilon_value (by norm_num) (by norm_num)]
  norm_num

end ArithCoh.Parshin.Genus3FromExamples
