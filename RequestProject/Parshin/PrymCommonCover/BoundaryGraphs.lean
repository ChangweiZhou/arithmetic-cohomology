import RequestProject.Parshin.PrymCommonCover.GraphEnergy
import RequestProject.Parshin.PrymCommonCover.IntervalEnergy

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace ArithCoh.Parshin.PrymCommonCover.BoundaryGraphs
open Envelope

/-! Actual finite oriented graphs, explicit unit Poisson solutions, and
ordinary interval integrals. The identification of these graphs and their
canonical measures with geometric cover degenerations is a standard
realization input; no claimed numerical resistance is assumed. -/

abbrev BipartiteVertex (m n : ℕ) := Fin m ⊕ Fin n
abbrev BipartiteEdge (m n : ℕ) := Fin m × Fin n
def bipartiteSrc {m n : ℕ} (e : BipartiteEdge m n) : BipartiteVertex m n := .inl e.1
def bipartiteDst {m n : ℕ} (e : BipartiteEdge m n) : BipartiteVertex m n := .inr e.2

theorem sum_single_value {I : Type*} [Fintype I] [DecidableEq I]
    (a : I) (A B : ℝ) :
    (∑ i, if i = a then A else B) = (Fintype.card I : ℝ) * B + (A - B) := by
  have h : ∀ i : I, (if i = a then A else B) = B + (if i = a then A - B else 0) := by
    intro i
    split_ifs <;> ring
  simp_rw [h]
  simp [Finset.sum_add_distrib, nsmul_eq_mul]

theorem sum_single_value_rev {I : Type*} [Fintype I] [DecidableEq I]
    (a : I) (A B : ℝ) :
    (∑ i, if a = i then A else B) = (Fintype.card I : ℝ) * B + (A - B) := by
  simpa only [eq_comm] using sum_single_value a A B

theorem laplacian_left {m n : ℕ} (ℓ : ℝ) (u : BipartiteVertex m n → ℝ) (a : Fin m) :
    laplacian bipartiteSrc bipartiteDst (fun _ => ℓ) u (.inl a) =
      ((n : ℝ) * u (.inl a) - ∑ b, u (.inr b)) / ℓ := by
  unfold laplacian divergence current gradient bipartiteSrc bipartiteDst
  simp only [Fintype.sum_prod_type, Sum.inl.injEq, Sum.inr_ne_inl, ite_false,
    sub_zero]
  simp [← Finset.sum_div, Finset.sum_sub_distrib, nsmul_eq_mul]

theorem laplacian_right {m n : ℕ} (ℓ : ℝ) (u : BipartiteVertex m n → ℝ) (b : Fin n) :
    laplacian bipartiteSrc bipartiteDst (fun _ => ℓ) u (.inr b) =
      ((m : ℝ) * u (.inr b) - ∑ a, u (.inl a)) / ℓ := by
  unfold laplacian divergence current gradient bipartiteSrc bipartiteDst
  simp only [Fintype.sum_prod_type, Sum.inr.injEq, Sum.inl_ne_inr, ite_false,
    zero_sub]
  rw [Finset.sum_comm]
  simp [← Finset.sum_div, Finset.sum_sub_distrib, nsmul_eq_mul]
  ring

def crossPotential {m n : ℕ} (ℓ : ℝ) (a : Fin m) (b : Fin n) : BipartiteVertex m n → ℝ
  | .inl i => if i = a then ℓ * ((m : ℝ) + n - 1) / (m * n)
      else ℓ * ((n : ℝ) - 1) / (m * n)
  | .inr j => if j = b then 0 else ℓ / m

theorem crossPotential_left_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ℓ : ℝ) (a : Fin m) (b : Fin n) :
    (∑ i, crossPotential ℓ a b (.inl i)) = ℓ := by
  rw [show (fun i => crossPotential ℓ a b (.inl i)) =
      (fun i => if i = a then ℓ * ((m : ℝ) + n - 1) / (m * n)
        else ℓ * ((n : ℝ) - 1) / (m * n)) from rfl, sum_single_value]
  simp only [Fintype.card_fin]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  field_simp [hm', hn']
  <;> ring

theorem crossPotential_right_sum {m n : ℕ} (ℓ : ℝ) (a : Fin m) (b : Fin n) :
    (∑ j, crossPotential ℓ a b (.inr j)) = ((n : ℝ) - 1) * ℓ / m := by
  change (∑ j, if j = b then (0 : ℝ) else ℓ / m) = _
  rw [sum_single_value]
  simp only [Fintype.card_fin]
  ring

theorem crossPotential_poisson {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (a : Fin m) (b : Fin n) (v : BipartiteVertex m n) :
    laplacian bipartiteSrc bipartiteDst (fun _ => ℓ) (crossPotential ℓ a b) v =
      (if v = .inl a then 1 else 0) - (if v = .inr b then 1 else 0) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  have hℓ' := ne_of_gt hℓ
  cases v with
  | inl i =>
    rw [laplacian_left, crossPotential_right_sum]
    by_cases hi : i = a <;> simp [crossPotential, hi]
    <;> field_simp [hm', hn', hℓ'] <;> ring_nf <;> simp
  | inr j =>
    rw [laplacian_right, crossPotential_left_sum hm hn]
    by_cases hj : j = b <;> simp [crossPotential, hj]
    <;> field_simp [hm', hn', hℓ'] <;> ring_nf <;> simp

theorem cross_effective_resistance {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (a : Fin m) (b : Fin n) :
    potentialEnergy bipartiteSrc bipartiteDst (fun _ => ℓ) (crossPotential ℓ a b) =
      ℓ * ((m : ℝ) + n - 1) / (m * n) := by
  have he := (unit_charge_energy bipartiteSrc bipartiteDst (fun _ => ℓ)
    (fun _ => hℓ) (crossPotential ℓ a b) (.inl a) (.inr b)
    (crossPotential_poisson hm hn ℓ hℓ a b)).1
  simpa [crossPotential] using he

def leftPairPotential {m n : ℕ} (ℓ : ℝ) (a b : Fin m) : BipartiteVertex m n → ℝ
  | .inl i => if i = a then 2 * ℓ / n else if i = b then 0 else ℓ / n
  | .inr _ => ℓ / n

theorem leftPairPotential_left_sum {m n : ℕ} (ℓ : ℝ) (a b : Fin m) (hab : a ≠ b) :
    (∑ i, leftPairPotential (n := n) ℓ a b (.inl i)) = (m : ℝ) * ℓ / n := by
  have h : ∀ i : Fin m, leftPairPotential (n := n) ℓ a b (.inl i) =
      ℓ / n + (if i = a then ℓ / n else 0) - (if i = b then ℓ / n else 0) := by
    intro i
    by_cases ha : i = a <;> by_cases hb : i = b
    <;> simp_all [leftPairPotential] <;> ring
  simp_rw [h]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, nsmul_eq_mul]
  <;> ring

theorem leftPairPotential_poisson {m n : ℕ} (hn : 0 < n)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (a b : Fin m) (hab : a ≠ b) (v : BipartiteVertex m n) :
    laplacian bipartiteSrc bipartiteDst (fun _ => ℓ) (leftPairPotential ℓ a b) v =
      (if v = .inl a then 1 else 0) - (if v = .inl b then 1 else 0) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  have hℓ' := ne_of_gt hℓ
  cases v with
  | inl i =>
    rw [laplacian_left]
    simp only [leftPairPotential, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    by_cases ha : i = a <;> by_cases hb : i = b
    <;> simp_all <;> field_simp [hn', hℓ'] <;> ring
  | inr j =>
    rw [laplacian_right, leftPairPotential_left_sum ℓ a b hab]
    simp [leftPairPotential]
    ring_nf
    simp

theorem left_effective_resistance {m n : ℕ} (hn : 0 < n)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (a b : Fin m) (hab : a ≠ b) :
    potentialEnergy bipartiteSrc bipartiteDst (fun _ => ℓ) (leftPairPotential (n := n) ℓ a b) =
      2 * ℓ / n := by
  have he := (unit_charge_energy bipartiteSrc bipartiteDst (fun _ => ℓ)
    (fun _ => hℓ) (leftPairPotential (n := n) ℓ a b) (.inl a) (.inl b)
    (leftPairPotential_poisson hn ℓ hℓ a b hab)).1
  simpa [leftPairPotential, hab, hab.symm] using he

theorem bipartite_swap_energy {m n : ℕ} (ℓ : ℝ) (u : BipartiteVertex n m → ℝ) :
    potentialEnergy (bipartiteSrc (m := m) (n := n)) bipartiteDst (fun _ => ℓ)
      (fun v => u v.swap) =
    potentialEnergy bipartiteSrc bipartiteDst (fun _ => ℓ) u := by
  unfold potentialEnergy gradient bipartiteSrc bipartiteDst
  simp only [Fintype.sum_prod_type, Sum.swap_inl, Sum.swap_inr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bipartite_swap_laplacian {m n : ℕ} (ℓ : ℝ)
    (u : BipartiteVertex n m → ℝ) (v : BipartiteVertex m n) :
    laplacian bipartiteSrc bipartiteDst (fun _ => ℓ) (fun x => u x.swap) v =
      laplacian bipartiteSrc bipartiteDst (fun _ => ℓ) u v.swap := by
  cases v <;> simp [laplacian_left, laplacian_right]

def rightPairPotential {m n : ℕ} (ℓ : ℝ) (a b : Fin n) : BipartiteVertex m n → ℝ :=
  fun v => leftPairPotential (m := n) (n := m) ℓ a b v.swap

theorem rightPairPotential_poisson {m n : ℕ} (hm : 0 < m)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (a b : Fin n) (hab : a ≠ b) (v : BipartiteVertex m n) :
    laplacian bipartiteSrc bipartiteDst (fun _ => ℓ) (rightPairPotential ℓ a b) v =
      (if v = .inr a then 1 else 0) - (if v = .inr b then 1 else 0) := by
  unfold rightPairPotential
  rw [bipartite_swap_laplacian,
    leftPairPotential_poisson hm ℓ hℓ a b hab]
  cases v <;> simp

theorem right_effective_resistance {m n : ℕ} (hm : 0 < m)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (a b : Fin n) (hab : a ≠ b) :
    potentialEnergy bipartiteSrc bipartiteDst (fun _ => ℓ) (rightPairPotential (m := m) ℓ a b) =
      2 * ℓ / m := by
  unfold rightPairPotential
  rw [bipartite_swap_energy]
  exact left_effective_resistance (m := n) (n := m) hm ℓ hℓ a b hab

def bipartitePotential {m n : ℕ} (ℓ : ℝ) :
    BipartiteVertex m n → BipartiteVertex m n → BipartiteVertex m n → ℝ
  | .inl a, .inl b => if a = b then fun _ => 0 else leftPairPotential ℓ a b
  | .inr a, .inr b => if a = b then fun _ => 0 else rightPairPotential ℓ a b
  | .inl a, .inr b => crossPotential ℓ a b
  | .inr b, .inl a => fun v => (-1 : ℝ) * crossPotential ℓ a b v

theorem bipartitePotential_poisson {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (p q v : BipartiteVertex m n) :
    laplacian bipartiteSrc bipartiteDst (fun _ => ℓ) (bipartitePotential ℓ p q) v =
      vertexCharge p v - vertexCharge q v := by
  cases p with
  | inl a =>
    cases q with
    | inl b =>
      by_cases hab : a = b
      · subst b
        simp [bipartitePotential, laplacian, divergence, current, gradient]
      · simpa [bipartitePotential, hab, vertexCharge] using
          leftPairPotential_poisson hn ℓ hℓ a b hab v
    | inr b =>
      simpa [bipartitePotential, vertexCharge] using crossPotential_poisson hm hn ℓ hℓ a b v
  | inr b =>
    cases q with
    | inl a =>
      change laplacian bipartiteSrc bipartiteDst (fun _ => ℓ)
        (fun v => (-1 : ℝ) * crossPotential ℓ a b v) v = _
      rw [laplacian_scalar, crossPotential_poisson hm hn ℓ hℓ a b]
      unfold vertexCharge
      ring
    | inr a =>
      by_cases hba : b = a
      · subst a
        simp [bipartitePotential, laplacian, divergence, current, gradient]
      · simpa [bipartitePotential, hba, vertexCharge] using
          rightPairPotential_poisson hm ℓ hℓ b a hba v

def bipartiteUnitPoisson {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    UnitPoissonSystem (bipartiteSrc (m := m) (n := n)) bipartiteDst (fun _ => ℓ) where
  potential := bipartitePotential ℓ
  poisson := bipartitePotential_poisson hm hn ℓ hℓ

def separatingResistance (ℓ : ℝ) : BipartiteVertex 16 4 → BipartiteVertex 16 4 → ℝ
  | .inl a, .inl b => if a = b then 0 else ℓ / 2
  | .inr a, .inr b => if a = b then 0 else ℓ / 8
  | .inl _, .inr _ => 19 * ℓ / 64
  | .inr _, .inl _ => 19 * ℓ / 64

def separatingCanonicalWeight : BipartiteVertex 16 4 → ℝ
  | .inl _ => 4
  | .inr _ => 48

theorem separating_resistance_all_pairs (ℓ : ℝ) (hℓ : 0 < ℓ)
    (p q : BipartiteVertex 16 4) :
    (bipartiteUnitPoisson (by norm_num) (by norm_num) ℓ hℓ).resistance p q =
      separatingResistance ℓ p q := by
  rw [UnitPoissonSystem.resistance_eq_voltage_difference (hℓ := fun _ => hℓ)]
  cases p with
  | inl a =>
    cases q with
    | inl b =>
      by_cases hab : a = b
      · subst b
        simp [bipartiteUnitPoisson, bipartitePotential, separatingResistance]
      · simp [bipartiteUnitPoisson, bipartitePotential, leftPairPotential,
          separatingResistance, hab, Ne.symm hab]
        ring
    | inr b =>
      norm_num [bipartiteUnitPoisson, bipartitePotential, crossPotential, separatingResistance]
      ring
  | inr b =>
    cases q with
    | inl a =>
      norm_num [bipartiteUnitPoisson, bipartitePotential, crossPotential, separatingResistance]
      ring
    | inr a =>
      by_cases hba : b = a
      · subst a
        simp [bipartiteUnitPoisson, bipartitePotential, separatingResistance]
      · simp [bipartiteUnitPoisson, bipartitePotential, rightPairPotential, leftPairPotential,
          separatingResistance, hba, Ne.symm hba]
        ring

theorem separating_resistance_cross (ℓ : ℝ) (hℓ : 0 < ℓ) (a : Fin 16) (b : Fin 4) :
    potentialEnergy bipartiteSrc bipartiteDst (fun _ => ℓ) (crossPotential ℓ a b) =
      separatingResistance ℓ (.inl a) (.inr b) := by
  rw [cross_effective_resistance (by norm_num) (by norm_num) ℓ hℓ a b]
  norm_num [separatingResistance]
  ring

theorem separating_resistance_left (ℓ : ℝ) (hℓ : 0 < ℓ) (a b : Fin 16) (hab : a ≠ b) :
    potentialEnergy bipartiteSrc bipartiteDst (fun _ => ℓ)
      (leftPairPotential (n := 4) ℓ a b) = separatingResistance ℓ (.inl a) (.inl b) := by
  rw [left_effective_resistance (by norm_num) ℓ hℓ a b hab]
  simp [separatingResistance, hab]
  ring

theorem separating_resistance_right (ℓ : ℝ) (hℓ : 0 < ℓ) (a b : Fin 4) (hab : a ≠ b) :
    potentialEnergy bipartiteSrc bipartiteDst (fun _ => ℓ)
      (rightPairPotential (m := 16) ℓ a b) = separatingResistance ℓ (.inr a) (.inr b) := by
  rw [right_effective_resistance (by norm_num) ℓ hℓ a b hab]
  simp [separatingResistance, hab]
  ring

def separatingTheta (ℓ : ℝ) : ℝ :=
  ∑ a, ∑ b, separatingCanonicalWeight a * separatingCanonicalWeight b *
    separatingResistance ℓ a b

theorem separatingTheta_value (ℓ : ℝ) : separatingTheta ℓ = 12672 * ℓ := by
  unfold separatingTheta
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib,
    separatingCanonicalWeight, separatingResistance]
  simp_rw [mul_ite, mul_zero]
  simp only [sum_single_value_rev]
  norm_num
  ring

/-- The standard edge-resistance interpolation gives this finite formula
for tau. Its edge and endpoint resistances above have explicit unit-current
solutions; the arithmetic value of tau is not an input. -/
def separatingTau (ℓ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (∑ e : BipartiteEdge 16 4,
    ((separatingResistance ℓ (bipartiteSrc e) (.inl 0) -
      separatingResistance ℓ (bipartiteDst e) (.inl 0)) ^ 2 / ℓ +
    ℓ / 3 * (1 - separatingResistance ℓ (bipartiteSrc e) (bipartiteDst e) / ℓ) ^ 2))

theorem separatingTau_value (ℓ : ℝ) (hℓ : ℓ ≠ 0) : separatingTau ℓ = 107 * ℓ / 32 := by
  have hterm : ∀ a : Fin 16, ∀ b : Fin 4,
      (separatingResistance ℓ (.inl a) (.inl 0) -
        separatingResistance ℓ (.inr b) (.inl 0)) ^ 2 / ℓ +
      ℓ / 3 * (1 - separatingResistance ℓ (.inl a) (.inr b) / ℓ) ^ 2 =
      if a = 0 then ℓ * ((19 / 64 : ℝ) ^ 2 + (45 / 64 : ℝ) ^ 2 / 3)
      else ℓ * ((13 / 64 : ℝ) ^ 2 + (45 / 64 : ℝ) ^ 2 / 3) := by
    intro a b
    by_cases ha : a = 0 <;> simp [separatingResistance, ha]
    <;> field_simp [hℓ] <;> ring
  unfold separatingTau
  simp only [Fintype.sum_prod_type, bipartiteSrc, bipartiteDst]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_ite]
  rw [sum_single_value]
  norm_num
  ring

def epsilonFromElectricalData (genus tau theta : ℝ) : ℝ :=
  (4 * genus - 4) / genus * tau + theta / (2 * genus)

theorem separating_epsilon_value (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    epsilonFromElectricalData 129 (separatingTau ℓ) (separatingTheta ℓ) =
      8048 * ℓ / 129 := by
  rw [separatingTau_value ℓ hℓ, separatingTheta_value]
  unfold epsilonFromElectricalData
  ring

abbrev BananaVertex := Bool
abbrev BananaEdge := Fin 32
def bananaSrc (_ : BananaEdge) : BananaVertex := false
def bananaDst (_ : BananaEdge) : BananaVertex := true
def bananaPotential (ℓ : ℝ) : BananaVertex → ℝ := fun v => if v then 0 else ℓ / 64

theorem banana_poisson (ℓ : ℝ) (hℓ : 0 < ℓ) (v : BananaVertex) :
    laplacian bananaSrc bananaDst (fun _ => ℓ / 2) (bananaPotential ℓ) v =
      (if v = false then 1 else 0) - (if v = true then 1 else 0) := by
  have hℓ' := ne_of_gt hℓ
  cases v <;>
    simp [laplacian, divergence, current, gradient, bananaSrc, bananaDst, bananaPotential]
    <;> field_simp [hℓ'] <;> ring

theorem banana_effective_resistance (ℓ : ℝ) (hℓ : 0 < ℓ) :
    potentialEnergy bananaSrc bananaDst (fun _ => ℓ / 2) (bananaPotential ℓ) = ℓ / 64 := by
  have he := (unit_charge_energy bananaSrc bananaDst (fun _ => ℓ / 2)
    (fun _ => by positivity) (bananaPotential ℓ) false true (banana_poisson ℓ hℓ)).1
  simpa [bananaPotential] using he

def bananaResistance (ℓ : ℝ) (p q : BananaVertex) : ℝ := if p = q then 0 else ℓ / 64

/-- Every banana unit charge has an explicit potential, including the two
zero self charges and the reversed nonzero charge. -/
def bananaPairPotential (ℓ : ℝ) : BananaVertex → BananaVertex → BananaVertex → ℝ
  | false, false => fun _ => 0
  | false, true => bananaPotential ℓ
  | true, false => fun v => (-1 : ℝ) * bananaPotential ℓ v
  | true, true => fun _ => 0

theorem bananaPairPotential_poisson (ℓ : ℝ) (hℓ : 0 < ℓ)
    (p q v : BananaVertex) :
    laplacian bananaSrc bananaDst (fun _ => ℓ / 2) (bananaPairPotential ℓ p q) v =
      vertexCharge p v - vertexCharge q v := by
  cases p <;> cases q
  · simp [bananaPairPotential, laplacian, divergence, current, gradient]
  · simpa [bananaPairPotential, vertexCharge] using banana_poisson ℓ hℓ v
  · change laplacian bananaSrc bananaDst (fun _ => ℓ / 2)
      (fun x => (-1 : ℝ) * bananaPotential ℓ x) v = _
    rw [laplacian_scalar, banana_poisson ℓ hℓ]
    unfold vertexCharge
    ring
  · simp [bananaPairPotential, laplacian, divergence, current, gradient]

def bananaUnitPoisson (ℓ : ℝ) (hℓ : 0 < ℓ) :
    UnitPoissonSystem bananaSrc bananaDst (fun _ => ℓ / 2) where
  potential := bananaPairPotential ℓ
  poisson := bananaPairPotential_poisson ℓ hℓ

/-- The finite resistance table used in theta and tau is the resistance
of the actual solved Poisson system for every ordered pair. -/
theorem banana_resistance_all_pairs (ℓ : ℝ) (hℓ : 0 < ℓ)
    (p q : BananaVertex) :
    (bananaUnitPoisson ℓ hℓ).resistance p q = bananaResistance ℓ p q := by
  rw [UnitPoissonSystem.resistance_eq_voltage_difference (hℓ := fun _ => by positivity)]
  cases p <;> cases q <;>
    simp [bananaUnitPoisson, bananaPairPotential, bananaPotential, bananaResistance]

def bananaTheta (ℓ : ℝ) : ℝ := ∑ p : BananaVertex, ∑ q : BananaVertex,
  (128 : ℝ) * 128 * bananaResistance ℓ p q

theorem bananaTheta_value (ℓ : ℝ) : bananaTheta ℓ = 512 * ℓ := by
  simp [bananaTheta, bananaResistance]
  ring

def bananaTau (ℓ : ℝ) : ℝ := (1 / 4 : ℝ) * (∑ _e : BananaEdge,
  ((bananaResistance ℓ false false - bananaResistance ℓ true false) ^ 2 / (ℓ / 2) +
    (ℓ / 2) / 3 * (1 - bananaResistance ℓ false true / (ℓ / 2)) ^ 2))

theorem bananaTau_value (ℓ : ℝ) (hℓ : ℓ ≠ 0) : bananaTau ℓ = 241 * ℓ / 192 := by
  simp [bananaTau, bananaResistance]
  field_simp [hℓ]
  <;> ring

theorem nonseparating_epsilon_value (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    epsilonFromElectricalData 129 (bananaTau ℓ) (bananaTheta ℓ) = 2696 * ℓ / 387 := by
  rw [bananaTau_value ℓ hℓ, bananaTheta_value]
  unfold epsilonFromElectricalData
  ring

theorem separating_census :
    16 * 4 - (16 + 4) + 1 = 45 ∧ 45 + 16 * 1 + 4 * 17 = 129 := by norm_num

theorem nonseparating_census :
    32 - 2 + 1 = 31 ∧ 31 + 2 * 49 = 129 ∧ (32 : ℚ) * (1 / 2) = 16 := by norm_num

/-- Standard graph-invariant identities use these independently computed
finite electrical constants. They have no arithmetic positivity content. -/
theorem separating_invariant_coefficients :
    (4 : ℚ) * ((19 / 64) ^ 2 + (45 / 64) ^ 2 / 3) / 4 +
      60 * ((13 / 64) ^ 2 + (45 / 64) ^ 2 / 3) / 4 = 107 / 32 ∧
    (16 : ℚ) * 15 * 4 ^ 2 / 2 + 4 * 3 * 48 ^ 2 / 8 +
      2 * 16 * 4 * 4 * 48 * (19 / 64) = 12672 ∧
    ((4 : ℚ) * 129 - 4) / 129 * (107 / 32) + 12672 / (2 * 129) = 8048 / 129 := by
  norm_num

theorem nonseparating_invariant_coefficients :
    (32 : ℚ) / 4 * (1 / 2048 + 961 / 6144) = 241 / 192 ∧
    (2 : ℚ) * 128 ^ 2 / 64 = 512 ∧
    ((4 : ℚ) * 129 - 4) / 129 * (241 / 192) + 512 / (2 * 129) = 2696 / 387 := by
  norm_num

end ArithCoh.Parshin.PrymCommonCover.BoundaryGraphs
