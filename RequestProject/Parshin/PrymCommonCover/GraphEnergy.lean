import RequestProject.Parshin.Envelope.GraphEnergy
import Mathlib.Topology.Order.Basic

/-!
# Probability energy and resistance on finite metric graphs

Formalization of the common-cover paper, §§6–7.

Finite graph energies are computed from actual gradients and edge flows.
Unit Poisson solutions are the connected finite-graph linear-algebra input;
simple oriented edge paths supply the competitors. No resistance, energy,
or total-length inequality is a structure field.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology

namespace ArithCoh.Parshin.PrymCommonCover

open Envelope

section FiniteAverages

variable {I E V : Type*} [Fintype I] [Fintype E] [Fintype V] [DecidableEq V]

/-- Jensen for a square, obtained from the exact nonnegative variance. -/
theorem weighted_square_le (w a : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hMass : ∑ i, w i = 1) :
    (∑ i, w i * a i) ^ 2 ≤ ∑ i, w i * (a i) ^ 2 := by
  let m : ℝ := ∑ i, w i * a i
  have hVariance : 0 ≤ ∑ i, w i * (a i - m) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hIdentity : (∑ i, w i * (a i - m) ^ 2) =
      (∑ i, w i * (a i) ^ 2) - 2 * m * (∑ i, w i * a i) +
        m ^ 2 * (∑ i, w i) := by
    calc
      _ = ∑ i, (w i * (a i) ^ 2 - 2 * m * (w i * a i) + m ^ 2 * w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hMass] at hIdentity
  dsimp [m] at hIdentity hVariance
  nlinarith

def weightedFlow (w : I → ℝ) (f : I → E → ℝ) (e : E) : ℝ :=
  ∑ i, w i * f i e

/-- Convexity is applied edge by edge, then the two finite sums are exchanged. -/
theorem flowEnergy_weighted_le (ℓ : E → ℝ) (hℓ : ∀ e, 0 ≤ ℓ e)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hMass : ∑ i, w i = 1)
    (f : I → E → ℝ) :
    flowEnergy ℓ (weightedFlow w f) ≤ ∑ i, w i * flowEnergy ℓ (f i) := by
  calc
    _ ≤ ∑ e, ℓ e * (∑ i, w i * (f i e) ^ 2) := by
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left
        (weighted_square_le w (fun i => f i e) hw hMass) (hℓ e)
    _ = _ := by
      unfold flowEnergy
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro e _
      ring

theorem divergence_weighted (src dst : E → V) (w : I → ℝ)
    (f : I → E → ℝ) (v : V) :
    divergence src dst (weightedFlow w f) v =
      ∑ i, w i * divergence src dst (f i) v := by
  have hTerm : ∀ e, ((if src e = v then ∑ i, w i * f i e else 0) -
      (if dst e = v then ∑ i, w i * f i e else 0)) =
      ∑ i, w i * ((if src e = v then f i e else 0) -
        (if dst e = v then f i e else 0)) := by
    intro e
    by_cases hs : src e = v <;> by_cases ht : dst e = v <;>
      simp [hs, ht, Finset.sum_sub_distrib, mul_sub]
  unfold divergence weightedFlow
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

def weightedPotential (w : I → ℝ) (u : I → V → ℝ) (v : V) : ℝ :=
  ∑ i, w i * u i v

theorem current_weighted (src dst : E → V) (ℓ : E → ℝ)
    (w : I → ℝ) (u : I → V → ℝ) :
    current src dst ℓ (weightedPotential w u) =
      weightedFlow w (fun i => current src dst ℓ (u i)) := by
  funext e
  unfold current gradient weightedPotential weightedFlow
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem laplacian_weighted (src dst : E → V) (ℓ : E → ℝ)
    (w : I → ℝ) (u : I → V → ℝ) (v : V) :
    laplacian src dst ℓ (weightedPotential w u) v =
      ∑ i, w i * laplacian src dst ℓ (u i) v := by
  unfold laplacian
  rw [current_weighted, divergence_weighted]

theorem current_scalar (src dst : E → V) (ℓ : E → ℝ) (u : V → ℝ) (a : ℝ) :
    current src dst ℓ (fun v => a * u v) = fun e => a * current src dst ℓ u e := by
  funext e
  unfold current gradient
  ring

theorem divergence_scalar (src dst : E → V) (f : E → ℝ) (a : ℝ) (v : V) :
    divergence src dst (fun e => a * f e) v = a * divergence src dst f v := by
  unfold divergence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : src e = v <;> by_cases ht : dst e = v <;> simp [hs, ht] <;> ring

theorem laplacian_scalar (src dst : E → V) (ℓ : E → ℝ) (u : V → ℝ) (a : ℝ) (v : V) :
    laplacian src dst ℓ (fun v => a * u v) v = a * laplacian src dst ℓ u v := by
  unfold laplacian
  rw [current_scalar, divergence_scalar]

theorem potentialEnergy_scalar (src dst : E → V) (ℓ : E → ℝ)
    (u : V → ℝ) (a : ℝ) :
    potentialEnergy src dst ℓ (fun v => a * u v) =
      a ^ 2 * potentialEnergy src dst ℓ u := by
  unfold potentialEnergy gradient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

end FiniteAverages

/-- Dirichlet energy depends only on the Poisson charge. This uses two
applications of the already proved electrical minimum principle. -/
theorem potentialEnergy_eq_of_laplacian_eq
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    (u v : V → ℝ)
    (hCharge : ∀ x, laplacian src dst ℓ u x = laplacian src dst ℓ v x) :
    potentialEnergy src dst ℓ u = potentialEnergy src dst ℓ v := by
  have huv := current_minimal src dst ℓ hℓ u (current src dst ℓ v)
    (fun x => (hCharge x).symm)
  have hvu := current_minimal src dst ℓ hℓ v (current src dst ℓ u) hCharge
  rw [energy_current src dst ℓ (fun e => ne_of_gt (hℓ e))] at huv hvu
  exact le_antisymm huv hvu

section Paths

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def vertexCharge (p v : V) : ℝ := if v = p then 1 else 0
def edgeUnitFlow (e : E) (e' : E) : ℝ := if e' = e then 1 else 0

theorem edgeUnitFlow_divergence (src dst : E → V) (e : E) (v : V) :
    divergence src dst (edgeUnitFlow e) v =
      vertexCharge (src e) v - vertexCharge (dst e) v := by
  unfold divergence
  rw [Finset.sum_eq_single e]
  · simp [edgeUnitFlow, vertexCharge, eq_comm]
  · intro e' _ hne
    simp [edgeUnitFlow, hne]
  · simp

/-- An actual simple oriented edge path. Distinctness is on edges, so loops
and parallel edges in the ambient graph are permitted. The orientation law
records the consecutive endpoints and the corresponding ±1 current. -/
structure SimpleEdgePath (src dst : E → V) where
  length : ℕ
  vertex : ℕ → V
  edge : Fin length → E
  edge_injective : Function.Injective edge
  sign : Fin length → ℝ
  oriented : ∀ i,
    (src (edge i) = vertex i ∧ dst (edge i) = vertex (i + 1) ∧ sign i = 1) ∨
    (dst (edge i) = vertex i ∧ src (edge i) = vertex (i + 1) ∧ sign i = -1)

namespace SimpleEdgePath

variable {src dst : E → V} (P : SimpleEdgePath src dst)

def flow : E → ℝ := weightedFlow P.sign (fun i => edgeUnitFlow (P.edge i))
def edgeSupport : Finset E := Finset.univ.image P.edge

theorem sign_sq (i : Fin P.length) : (P.sign i) ^ 2 = 1 := by
  rcases P.oriented i with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> norm_num

theorem flow_divergence (v : V) :
    divergence src dst P.flow v =
      vertexCharge (P.vertex 0) v - vertexCharge (P.vertex P.length) v := by
  unfold flow
  rw [divergence_weighted]
  simp_rw [edgeUnitFlow_divergence]
  have hOriented : ∀ i : Fin P.length,
      P.sign i * (vertexCharge (src (P.edge i)) v -
        vertexCharge (dst (P.edge i)) v) =
      vertexCharge (P.vertex i) v - vertexCharge (P.vertex (i + 1)) v := by
    intro i
    rcases P.oriented i with ⟨hs, ht, h⟩ | ⟨ht, hs, h⟩
    · rw [hs, ht, h, one_mul]
    · rw [hs, ht, h]
      ring
  simp_rw [hOriented]
  calc
    _ = ∑ i ∈ Finset.range P.length,
        (vertexCharge (P.vertex i) v - vertexCharge (P.vertex (i + 1)) v) :=
      Fin.sum_univ_eq_sum_range _ _
    _ = _ := Finset.sum_range_sub' _ _

theorem flow_sq (e : E) : (P.flow e) ^ 2 = if e ∈ P.edgeSupport then 1 else 0 := by
  by_cases he : e ∈ P.edgeSupport
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    have hValue : P.flow e = P.sign i := by
      unfold flow weightedFlow
      rw [Finset.sum_eq_single i]
      · simp [edgeUnitFlow, hi]
      · intro j _ hji
        have hne : e ≠ P.edge j := by
          intro hj
          apply hji
          exact P.edge_injective (hj.symm.trans hi.symm)
        simp [edgeUnitFlow, hne]
      · simp
    rw [hValue, P.sign_sq, if_pos he]
  · have hNone : ∀ i, e ≠ P.edge i := by
      intro i hi
      exact he (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩)
    simp [flow, weightedFlow, edgeUnitFlow, hNone, he]

/-- The path competitor's energy is the sum of its actual edge lengths. -/
theorem flowEnergy_eq_pathLength (ℓ : E → ℝ) :
    flowEnergy ℓ P.flow = ∑ i : Fin P.length, ℓ (P.edge i) := by
  unfold flowEnergy
  simp_rw [P.flow_sq, mul_ite, mul_one, mul_zero]
  calc
    (∑ e, if e ∈ P.edgeSupport then ℓ e else 0) = ∑ e ∈ P.edgeSupport, ℓ e := by
      simp
    _ = _ := by
      unfold edgeSupport
      rw [Finset.sum_image]
      exact fun i _ j _ hij => P.edge_injective hij

theorem flowEnergy_le_totalLength (ℓ : E → ℝ) (hℓ : ∀ e, 0 ≤ ℓ e) :
    flowEnergy ℓ P.flow ≤ ∑ e, ℓ e := by
  unfold flowEnergy
  apply Finset.sum_le_sum
  intro e _
  rw [P.flow_sq]
  split_ifs <;> simp [hℓ e]

end SimpleEdgePath

end Paths

section ProbabilityEnergy

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

structure FiniteProbability (V : Type*) [Fintype V] where
  weight : V → ℝ
  nonnegative : ∀ v, 0 ≤ weight v
  mass_one : ∑ v, weight v = 1

/-- Standard connected finite-graph Poisson producer, with actual equations.
No variational or resistance inequality is an input. -/
structure UnitPoissonSystem (src dst : E → V) (ℓ : E → ℝ) where
  potential : V → V → V → ℝ
  poisson : ∀ p q v, laplacian src dst ℓ (potential p q) v =
    vertexCharge p v - vertexCharge q v

namespace UnitPoissonSystem

variable {src dst : E → V} {ℓ : E → ℝ} (U : UnitPoissonSystem src dst ℓ)

def resistance (p q : V) : ℝ := potentialEnergy src dst ℓ (U.potential p q)

theorem resistance_nonnegative (hℓ : ∀ e, 0 < ℓ e) (p q : V) :
    0 ≤ U.resistance p q := by
  unfold resistance
  rw [← energy_current src dst ℓ (fun e => ne_of_gt (hℓ e))]
  exact flowEnergy_nonneg ℓ (fun e => (hℓ e).le) _

/-- Effective resistance is the actual unit-current voltage difference. -/
theorem resistance_eq_voltage_difference (hℓ : ∀ e, 0 < ℓ e) (p q : V) :
    U.resistance p q = U.potential p q p - U.potential p q q := by
  exact (unit_charge_energy src dst ℓ hℓ (U.potential p q) p q
    (fun v => by simpa [vertexCharge] using U.poisson p q v)).1

theorem resistance_self (hℓ : ∀ e, 0 < ℓ e) (p : V) : U.resistance p p = 0 := by
  rw [U.resistance_eq_voltage_difference hℓ, sub_self]

theorem resistance_symmetric (hℓ : ∀ e, 0 < ℓ e) (p q : V) :
    U.resistance p q = U.resistance q p := by
  have hCharge : ∀ v, laplacian src dst ℓ (U.potential p q) v =
      laplacian src dst ℓ (fun x => (-1 : ℝ) * U.potential q p x) v := by
    intro v
    rw [laplacian_scalar, U.poisson, U.poisson]
    ring
  unfold resistance
  rw [potentialEnergy_eq_of_laplacian_eq src dst ℓ hℓ _ _ hCharge,
    potentialEnergy_scalar]
  norm_num

theorem resistance_le_path (hℓ : ∀ e, 0 < ℓ e) (p q : V)
    (P : SimpleEdgePath src dst) (hp : P.vertex 0 = p) (hq : P.vertex P.length = q) :
    U.resistance p q ≤ ∑ i : Fin P.length, ℓ (P.edge i) := by
  have hComp : ∀ v, divergence src dst P.flow v =
      laplacian src dst ℓ (U.potential p q) v := by
    intro v
    rw [P.flow_divergence, U.poisson, hp, hq]
  exact (current_minimal src dst ℓ hℓ (U.potential p q) P.flow hComp).trans_eq
    (P.flowEnergy_eq_pathLength ℓ)

theorem resistance_le_totalLength (hℓ : ∀ e, 0 < ℓ e) (p q : V)
    (P : SimpleEdgePath src dst) (hp : P.vertex 0 = p) (hq : P.vertex P.length = q) :
    U.resistance p q ≤ ∑ e, ℓ e := by
  have hComp : ∀ v, divergence src dst P.flow v =
      laplacian src dst ℓ (U.potential p q) v := by
    intro v
    rw [P.flow_divergence, U.poisson, hp, hq]
  exact (current_minimal src dst ℓ hℓ (U.potential p q) P.flow hComp).trans
    (P.flowEnergy_le_totalLength ℓ (fun e => (hℓ e).le))

def transportWeight (μ ν : FiniteProbability V) (pq : V × V) : ℝ :=
  μ.weight pq.1 * ν.weight pq.2

theorem transportWeight_nonnegative (μ ν : FiniteProbability V) (pq : V × V) :
    0 ≤ transportWeight μ ν pq := mul_nonneg (μ.nonnegative _) (ν.nonnegative _)

theorem transportWeight_mass_one (μ ν : FiniteProbability V) :
    ∑ pq, transportWeight μ ν pq = 1 := by
  unfold transportWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ν.mass_one, mul_one]
  exact μ.mass_one

/-- Explicit potential of μ−ν, constructed by mixing solved unit currents. -/
def probabilityPotential (μ ν : FiniteProbability V) : V → ℝ :=
  weightedPotential (transportWeight μ ν) (fun pq => U.potential pq.1 pq.2)

theorem probabilityPotential_poisson (μ ν : FiniteProbability V) (v : V) :
    laplacian src dst ℓ (U.probabilityPotential μ ν) v = μ.weight v - ν.weight v := by
  unfold probabilityPotential
  rw [laplacian_weighted]
  simp_rw [U.poisson]
  unfold transportWeight vertexCharge
  rw [Fintype.sum_prod_type]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  simp [← Finset.mul_sum, ← Finset.sum_mul, mul_ite,
    μ.mass_one, ν.mass_one, eq_comm]

def probabilityEnergy (μ ν : FiniteProbability V) : ℝ :=
  potentialEnergy src dst ℓ (U.probabilityPotential μ ν)

/-- Finite probability energy is at most the mean pairwise resistance. -/
theorem probabilityEnergy_le_average (hℓ : ∀ e, 0 < ℓ e)
    (μ ν : FiniteProbability V) :
    U.probabilityEnergy μ ν ≤ ∑ pq,
      transportWeight μ ν pq * U.resistance pq.1 pq.2 := by
  unfold probabilityEnergy probabilityPotential resistance
  rw [← energy_current src dst ℓ (fun e => ne_of_gt (hℓ e)), current_weighted]
  have h := flowEnergy_weighted_le ℓ (fun e => (hℓ e).le)
    (transportWeight μ ν) (transportWeight_nonnegative μ ν)
    (transportWeight_mass_one μ ν) (fun pq => current src dst ℓ (U.potential pq.1 pq.2))
  simpa only [energy_current src dst ℓ (fun e => ne_of_gt (hℓ e))] using h

/-- The resistance diameter may be any common upper bound; the theorem
derives the probability energy bound from the actual unit solutions. -/
theorem probabilityEnergy_bounds (hℓ : ∀ e, 0 < ℓ e)
    (μ ν : FiniteProbability V) (diameter : ℝ)
    (hDiameter : ∀ p q, U.resistance p q ≤ diameter) :
    0 ≤ U.probabilityEnergy μ ν ∧ U.probabilityEnergy μ ν ≤ diameter := by
  constructor
  · unfold probabilityEnergy
    rw [← energy_current src dst ℓ (fun e => ne_of_gt (hℓ e))]
    exact flowEnergy_nonneg ℓ (fun e => (hℓ e).le) _
  · calc
      _ ≤ ∑ pq, transportWeight μ ν pq * U.resistance pq.1 pq.2 :=
        U.probabilityEnergy_le_average hℓ μ ν
      _ ≤ ∑ pq, transportWeight μ ν pq * diameter :=
        Finset.sum_le_sum (fun pq _ => mul_le_mul_of_nonneg_left
          (hDiameter _ _) (transportWeight_nonnegative μ ν pq))
      _ = diameter := by rw [← Finset.sum_mul, transportWeight_mass_one, one_mul]

/-- Actual simple paths prove the upper bound; it is not a supplied
inequality about resistance, diameter, or probability energy. -/
theorem probabilityEnergy_le_totalLength (hℓ : ∀ e, 0 < ℓ e)
    (μ ν : FiniteProbability V)
    (path : V → V → SimpleEdgePath src dst)
    (hStart : ∀ p q, (path p q).vertex 0 = p)
    (hEnd : ∀ p q, (path p q).vertex (path p q).length = q) :
    0 ≤ U.probabilityEnergy μ ν ∧ U.probabilityEnergy μ ν ≤ ∑ e, ℓ e :=
  U.probabilityEnergy_bounds hℓ μ ν _ (fun p q =>
    U.resistance_le_totalLength hℓ p q (path p q) (hStart p q) (hEnd p q))

section Diameter

variable [Nonempty V]

def resistanceDiameter : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun pq : V × V => U.resistance pq.1 pq.2)

theorem resistance_le_diameter (p q : V) : U.resistance p q ≤ U.resistanceDiameter := by
  exact Finset.le_sup' (fun pq : V × V => U.resistance pq.1 pq.2)
    (Finset.mem_univ (p, q))

theorem resistanceDiameter_le_totalLength (hℓ : ∀ e, 0 < ℓ e)
    (path : V → V → SimpleEdgePath src dst)
    (hStart : ∀ p q, (path p q).vertex 0 = p)
    (hEnd : ∀ p q, (path p q).vertex (path p q).length = q) :
    U.resistanceDiameter ≤ ∑ e, ℓ e := by
  exact Finset.sup'_le _ _ (fun pq _ =>
    U.resistance_le_totalLength hℓ pq.1 pq.2 (path pq.1 pq.2)
      (hStart pq.1 pq.2) (hEnd pq.1 pq.2))

theorem probabilityEnergy_diameter_totalLength (hℓ : ∀ e, 0 < ℓ e)
    (μ ν : FiniteProbability V)
    (path : V → V → SimpleEdgePath src dst)
    (hStart : ∀ p q, (path p q).vertex 0 = p)
    (hEnd : ∀ p q, (path p q).vertex (path p q).length = q) :
    0 ≤ U.probabilityEnergy μ ν ∧
      U.probabilityEnergy μ ν ≤ U.resistanceDiameter ∧
      U.resistanceDiameter ≤ ∑ e, ℓ e := by
  obtain ⟨hNonnegative, hDiameter⟩ := U.probabilityEnergy_bounds hℓ μ ν
    U.resistanceDiameter U.resistance_le_diameter
  exact ⟨hNonnegative, hDiameter,
    U.resistanceDiameter_le_totalLength hℓ path hStart hEnd⟩

end Diameter

end UnitPoissonSystem

end ProbabilityEnergy

/-!
For a metrized graph, a finite atomic measure can be placed on vertices
after subdivision. The remaining continuous-measure foundation is atomic
approximation and convergence of the continuous resistance-kernel energy.
The receipt below stores finite electrical data and that convergence, never
the desired energy bound. Preservation of total length is the subdivision
identity, rather than an upper bound on any energy.
-/

structure AtomicGraphApproximation (limitEnergy totalLength : ℝ) where
  Vertex : ℕ → Type
  Edge : ℕ → Type
  [vertexFintype : ∀ n, Fintype (Vertex n)]
  [edgeFintype : ∀ n, Fintype (Edge n)]
  [vertexDecidableEq : ∀ n, DecidableEq (Vertex n)]
  [edgeDecidableEq : ∀ n, DecidableEq (Edge n)]
  src : ∀ n, Edge n → Vertex n
  dst : ∀ n, Edge n → Vertex n
  lengths : ∀ n, Edge n → ℝ
  positive : ∀ n e, 0 < lengths n e
  μ : ∀ n, FiniteProbability (Vertex n)
  ν : ∀ n, FiniteProbability (Vertex n)
  poisson : ∀ n, UnitPoissonSystem (src n) (dst n) (lengths n)
  path : ∀ n, Vertex n → Vertex n → SimpleEdgePath (src n) (dst n)
  starts : ∀ n p q, (path n p q).vertex 0 = p
  ends : ∀ n p q, (path n p q).vertex (path n p q).length = q
  length_preserved : ∀ n, (∑ e, lengths n e) = totalLength
  energy_converges : Filter.Tendsto
    (fun n => (poisson n).probabilityEnergy (μ n) (ν n))
    Filter.atTop (𝓝 limitEnergy)

/-- Passage to continuous measures consumes kernel convergence, while
each approximate energy inequality is derived by the finite graph theorem. -/
theorem continuous_energy_bounds {energy length : ℝ}
    (A : AtomicGraphApproximation energy length) : 0 ≤ energy ∧ energy ≤ length := by
  letI vertexI (n : ℕ) : Fintype (A.Vertex n) := A.vertexFintype n
  letI edgeI (n : ℕ) : Fintype (A.Edge n) := A.edgeFintype n
  letI vertexEq (n : ℕ) : DecidableEq (A.Vertex n) := A.vertexDecidableEq n
  letI edgeEq (n : ℕ) : DecidableEq (A.Edge n) := A.edgeDecidableEq n
  have hFinite : ∀ n,
      0 ≤ (A.poisson n).probabilityEnergy (A.μ n) (A.ν n) ∧
        (A.poisson n).probabilityEnergy (A.μ n) (A.ν n) ≤ length := by
    intro n
    obtain ⟨h₀, h₁⟩ := (A.poisson n).probabilityEnergy_le_totalLength
      (A.positive n) (A.μ n) (A.ν n) (A.path n) (A.starts n) (A.ends n)
    exact ⟨h₀, by simpa [A.length_preserved n] using h₁⟩
  exact ⟨ge_of_tendsto A.energy_converges (Filter.Eventually.of_forall fun n => (hFinite n).1),
    le_of_tendsto A.energy_converges (Filter.Eventually.of_forall fun n => (hFinite n).2)⟩

end ArithCoh.Parshin.PrymCommonCover
