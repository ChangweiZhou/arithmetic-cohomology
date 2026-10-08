import RequestProject.Parshin.Genus3MixedGraph.GreenSolver

/-! The base elliptic-loop/elliptic-bridge network and its actual resistance. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph
open Envelope PrymCommonCover

def baseSrc (_e : Fin 2) : Fin 2 := 0
def baseDst (e : Fin 2) : Fin 2 := e
def baseLengths (x y : ℝ) (e : Fin 2) : ℝ := if e=0 then x else y
def baseWeight (v : Fin 2) : ℝ := if v=0 then 3 else 1
def baseVertexGenus (_v : Fin 2) : ℕ := 1
def baseGenus : ℕ := Fintype.card (Fin 2) + 1 - Fintype.card (Fin 2) +
  ∑ v : Fin 2, baseVertexGenus v

theorem baseGenus_value : baseGenus = 3 := by decide

theorem baseLengths_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (e : Fin 2) :
    0 < baseLengths x y e := by
  fin_cases e
  · simpa [baseLengths] using hx
  · simpa [baseLengths] using hy

def basePotential (y : ℝ) (p q v : Fin 2) : ℝ :=
  y*(vertexCharge p 0 - vertexCharge q 0)*(if v=0 then 1 else 0)

theorem basePotential_poisson {x y : ℝ} (hy : 0 < y) (p q v : Fin 2) :
    laplacian baseSrc baseDst (baseLengths x y) (basePotential y p q) v =
      vertexCharge p v - vertexCharge q v := by
  fin_cases p <;> fin_cases q <;> fin_cases v <;>
    norm_num [laplacian, divergence, current, gradient, baseSrc, baseDst,
      baseLengths, basePotential, vertexCharge, Fin.sum_univ_two, hy.ne'] <;> ring

def baseUnitPoisson (x y : ℝ) (hy : 0 < y) :
    UnitPoissonSystem baseSrc baseDst (baseLengths x y) where
  potential := basePotential y
  poisson := basePotential_poisson hy

def baseResistance (y : ℝ) (p q : Fin 2) : ℝ := if p=q then 0 else y

theorem baseResistance_eq_actual {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p q : Fin 2) :
    (baseUnitPoisson x y hy).resistance p q = baseResistance y p q := by
  rw [UnitPoissonSystem.resistance_eq_voltage_difference
    (hℓ := baseLengths_pos hx hy)]
  change basePotential y p q p - basePotential y p q q = _
  fin_cases p <;> fin_cases q <;> simp [basePotential, baseResistance, vertexCharge]

def baseDelta (x y : ℝ) : ℝ := ∑ e : Fin 2, baseLengths x y e
def baseTheta (y : ℝ) : ℝ :=
  ∑ v : Fin 2, ∑ w : Fin 2, baseWeight v * baseWeight w * baseResistance y v w
def baseTau (x y : ℝ) (p : Fin 2) : ℝ :=
  (1/4)*∑ e : Fin 2,
    ((baseResistance y (baseSrc e) p - baseResistance y (baseDst e) p)^2/baseLengths x y e +
      baseLengths x y e/3*(1-baseResistance y (baseSrc e) (baseDst e)/baseLengths x y e)^2)

theorem baseDelta_value (x y : ℝ) : baseDelta x y = x+y := by simp [baseDelta, baseLengths, Fin.sum_univ_two]
theorem baseTheta_value (y : ℝ) : baseTheta y = 6*y := by
  norm_num [baseTheta, baseWeight, baseResistance, Fin.sum_univ_two] <;> ring

theorem baseTau_value {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Fin 2) :
    baseTau x y p = x/12+y/4 := by
  fin_cases p <;>
    norm_num [baseTau, baseSrc, baseDst, baseLengths, baseResistance, Fin.sum_univ_two] <;>
    field_simp [hx.ne', hy.ne'] <;> ring

def baseEpsilon (x y : ℝ) (p : Fin 2) : ℝ := (8/3)*baseTau x y p + baseTheta y/6

theorem baseEpsilon_value {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : Fin 2) :
    baseEpsilon x y p = 2*x/9+5*y/3 := by
  rw [baseEpsilon, baseTau_value hx hy, baseTheta_value]
  ring

end ArithCoh.Parshin.Genus3MixedGraph
