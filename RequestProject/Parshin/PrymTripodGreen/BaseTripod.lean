import RequestProject.Parshin.PrymCommonCover.GraphEnergy
import RequestProject.Parshin.PrymTripodGreen.EdgeIntegral

/-! The actual genus-three base star, with three genus-one leaves and
canonical weight one at every vertex. Its unit currents are constructed. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTripodGreen
open PrymCommonCover Envelope

@[simp] private theorem f3_one_ne_zero : (1 : Fin 3) ≠ 0 := by decide
@[simp] private theorem f3_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
@[simp] private theorem f3_two_ne_one : (2 : Fin 3) ≠ 1 := by decide
@[simp] private theorem f3_zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
@[simp] private theorem f3_one_ne_two : (1 : Fin 3) ≠ 2 := by decide
@[simp] private theorem f3_zero_ne_one : (0 : Fin 3) ≠ 1 := by decide

abbrev BaseVertex := Option (Fin 3)
def baseSrc (_ : Fin 3) : BaseVertex := none
def baseDst (i : Fin 3) : BaseVertex := some i

def baseVertexGenus : BaseVertex → ℕ
  | none => 0
  | some _ => 1

def baseValence (v : BaseVertex) : ℕ :=
  (Finset.univ.filter (fun i : Fin 3 => baseSrc i = v ∨ baseDst i = v)).card

theorem baseCanonicalWeight_one : ∀ v : BaseVertex,
    1 + 2 = baseValence v + 2 * baseVertexGenus v := by
  decide +kernel

def baseWeightedGenus : ℕ :=
  Fintype.card (Fin 3) + 1 - Fintype.card BaseVertex + ∑ v : BaseVertex, baseVertexGenus v

theorem baseWeightedGenus_value : baseWeightedGenus = 3 := by
  norm_num [baseWeightedGenus, baseVertexGenus, Fintype.sum_option]

theorem baseLaplacian_none (ell : Fin 3 → ℝ) (u : BaseVertex → ℝ) :
    laplacian baseSrc baseDst ell u none = ∑ i : Fin 3, (u none - u (some i)) / ell i := by
  simp [laplacian, divergence, current, gradient, baseSrc, baseDst]

theorem baseLaplacian_some (ell : Fin 3 → ℝ) (u : BaseVertex → ℝ) (i : Fin 3) :
    laplacian baseSrc baseDst ell u (some i) = (u (some i)-u none)/ell i := by
  simp [laplacian, divergence, current, gradient, baseSrc, baseDst, eq_comm]
  ring

def basePotential (ell : Fin 3 → ℝ) (p q : BaseVertex) : BaseVertex → ℝ
  | none => 0
  | some i => ell i * (vertexCharge p (some i) - vertexCharge q (some i))

theorem basePotential_poisson (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (p q v : BaseVertex) :
    laplacian baseSrc baseDst ell (basePotential ell p q) v =
      vertexCharge p v - vertexCharge q v := by
  have hzero : (∑ w : BaseVertex, (vertexCharge p w - vertexCharge q w)) = 0 := by
    simp [vertexCharge, Finset.sum_sub_distrib]
  cases v with
  | none =>
      rw [baseLaplacian_none]
      have ht (i : Fin 3) :
          (basePotential ell p q none - basePotential ell p q (some i)) / ell i =
            -(vertexCharge p (some i) - vertexCharge q (some i)) := by
        simp only [basePotential]
        field_simp [(hell i).ne']
        ring
      simp_rw [ht]
      rw [Finset.sum_neg_distrib]
      simp only [Fintype.sum_option] at hzero
      linarith
  | some i =>
      rw [baseLaplacian_some]
      simp [basePotential, (hell i).ne']

def baseUnitPoisson (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    UnitPoissonSystem baseSrc baseDst ell where
  potential := basePotential ell
  poisson := basePotential_poisson ell hell

def baseResistance (ell : Fin 3 → ℝ) (p q : BaseVertex) : ℝ :=
  basePotential ell p q p - basePotential ell p q q

theorem baseResistance_eq_actual (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (p q : BaseVertex) :
    (baseUnitPoisson ell hell).resistance p q = baseResistance ell p q := by
  rw [UnitPoissonSystem.resistance_eq_voltage_difference (hℓ := hell)]
  rfl

theorem baseResistance_edge (ell : Fin 3 → ℝ) (i : Fin 3) :
    baseResistance ell none (some i) = ell i := by
  simp [baseResistance, basePotential, vertexCharge]

theorem baseResistance_to_center (ell : Fin 3 → ℝ) (i : Fin 3) :
    baseResistance ell (some i) none = ell i := by
  simp [baseResistance, basePotential, vertexCharge]

def baseTheta (ell : Fin 3 → ℝ) : ℝ :=
  ∑ p : BaseVertex, ∑ q : BaseVertex, baseResistance ell p q

theorem baseTheta_value (ell : Fin 3 → ℝ) : baseTheta ell = 6 * ∑ i : Fin 3, ell i := by
  norm_num [baseTheta, baseResistance, basePotential, vertexCharge,
    Fintype.sum_option, Fin.sum_univ_three]
  simp only [Option.some_ne_none, ↓reduceIte]
  ring

def baseTau (ell : Fin 3 → ℝ) : ℝ :=
  (1/4) * ∑ i : Fin 3,
    ((baseResistance ell (baseSrc i) none - baseResistance ell (baseDst i) none)^2 / ell i +
      ell i / 3 * (1 - baseResistance ell (baseSrc i) (baseDst i) / ell i)^2)

theorem baseTau_value (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    baseTau ell = (∑ i : Fin 3, ell i) / 4 := by
  have ht (i : Fin 3) :
      ((baseResistance ell (baseSrc i) none - baseResistance ell (baseDst i) none)^2 / ell i +
        ell i / 3 * (1 - baseResistance ell (baseSrc i) (baseDst i) / ell i)^2) = ell i := by
    simp only [baseSrc, baseDst, baseResistance_to_center, baseResistance_edge]
    simp [baseResistance, basePotential, (hell i).ne']
    field_simp [(hell i).ne']
  simp only [baseTau, ht]
  ring

def baseElectricalEpsilon (ell : Fin 3 → ℝ) : ℝ := (8/3) * baseTau ell + baseTheta ell / 6
def baseDelta (ell : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, ell i

theorem baseElectricalEpsilon_value (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    baseElectricalEpsilon ell = (5/3) * ∑ i : Fin 3, ell i := by
  rw [baseElectricalEpsilon, baseTau_value ell hell, baseTheta_value]
  ring

end ArithCoh.Parshin.PrymTripodGreen
