module
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymM3

/-- Finite incidence data and nonnegative component genera. This structure
does not construct a nodal curve or assert that its incidence graph is connected. -/
structure BoundaryGraph (V E : Type*) where
  source : E → V
  target : E → V
  componentGenus : V → ℕ

namespace BoundaryGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Each edge contributes one half-edge at each endpoint; a loop contributes two. -/
def valence (G : BoundaryGraph V E) (v : V) : ℕ :=
  ∑ e, ((if G.source e = v then 1 else 0) + (if G.target e = v then 1 else 0))

def stabilityWeight (G : BoundaryGraph V E) (v : V) : ℤ :=
  2 * (G.componentGenus v : ℤ) - 2 + (G.valence v : ℤ)

def Stable (G : BoundaryGraph V E) : Prop := ∀ v, 0 < G.stabilityWeight v

/-- Euler expression for cycle rank. It equals the first Betti number on
a connected graph; for arbitrary incidence data it can be negative. -/
def cycleRankEuler (_G : BoundaryGraph V E) : ℤ :=
  (Fintype.card E : ℤ) - (Fintype.card V : ℤ) + 1

/-- The genus-three Euler identity for a connected weighted dual graph,
written without truncated natural-number subtraction. Connectivity and
geometric realization are not supplied by this predicate. -/
def GenusThreeEuler (G : BoundaryGraph V E) : Prop :=
  (∑ v, G.componentGenus v) + Fintype.card E + 1 = Fintype.card V + 3

/-- Handshake is derived from the actual endpoint data, including loops. -/
theorem handshake (G : BoundaryGraph V E) :
    (∑ v, G.valence v) = 2 * Fintype.card E := by
  classical
  unfold valence
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, eq_comm, Nat.mul_comm]

theorem handshake_int (G : BoundaryGraph V E) :
    (∑ v, (G.valence v : ℤ)) = 2 * (Fintype.card E : ℤ) := by
  exact_mod_cast G.handshake

omit [DecidableEq V] in
theorem genus_three_euler_int (G : BoundaryGraph V E) (hg : G.GenusThreeEuler) :
    (∑ v, (G.componentGenus v : ℤ)) + (Fintype.card E : ℤ) -
      (Fintype.card V : ℤ) = 2 := by
  have hh : (∑ v, (G.componentGenus v : ℤ)) + (Fintype.card E : ℤ) + 1 =
      (Fintype.card V : ℤ) + 3 := by
    exact_mod_cast hg
  linarith

omit [DecidableEq V] in
theorem component_genus_plus_cycle_rank (G : BoundaryGraph V E)
    (hg : G.GenusThreeEuler) :
    (∑ v, (G.componentGenus v : ℤ)) + G.cycleRankEuler = 3 := by
  have he := G.genus_three_euler_int hg
  unfold cycleRankEuler
  linarith

omit [DecidableEq V] in
/-- Numerical exponent ledger for `2 * abelianRank + toricRank`.
It does not count a Jacobian's 2-torsion or construct a semiabelian model. -/
theorem two_torsion_exponent_ledger (G : BoundaryGraph V E) (hg : G.GenusThreeEuler) :
    2 * (∑ v, (G.componentGenus v : ℤ)) + G.cycleRankEuler = 6 - G.cycleRankEuler := by
  have he := G.component_genus_plus_cycle_rank hg
  linarith

omit [DecidableEq V] in
/-- Nonnegative cycle rank must be justified separately, for example
by a connected-graph argument. With it the genus identity gives the range 0..3. -/
theorem cycle_rank_bounds (G : BoundaryGraph V E) (hg : G.GenusThreeEuler)
    (hb : 0 ≤ G.cycleRankEuler) : 0 ≤ G.cycleRankEuler ∧ G.cycleRankEuler ≤ 3 := by
  have he := G.component_genus_plus_cycle_rank hg
  have hn : 0 ≤ ∑ v, (G.componentGenus v : ℤ) :=
    Finset.sum_nonneg (fun v _ => Int.natCast_nonneg _)
  exact ⟨hb, by linarith⟩

/-- The total stability weight is 2g-2=4. This is an incidence/genus
calculation, rather than a dimension hypothesis. -/
theorem stability_weight_sum (G : BoundaryGraph V E) (hg : G.GenusThreeEuler) :
    (∑ v, G.stabilityWeight v) = 4 := by
  have hh := G.handshake_int
  have he := G.genus_three_euler_int hg
  have hs : (∑ v, G.stabilityWeight v) =
      2 * (∑ v, (G.componentGenus v : ℤ)) - 2 * (Fintype.card V : ℤ) +
        ∑ v, (G.valence v : ℤ) := by
    simp only [stabilityWeight, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hs]
  linarith

/-- Every stable vertex consumes at least one of the four integral
stability-weight units. -/
theorem vertex_count_le_four (G : BoundaryGraph V E)
    (hg : G.GenusThreeEuler) (hs : G.Stable) : Fintype.card V ≤ 4 := by
  have hbound : (Fintype.card V : ℤ) ≤ ∑ v, G.stabilityWeight v := by
    calc
      (Fintype.card V : ℤ) = ∑ _ : V, (1 : ℤ) := by simp
      _ ≤ ∑ v, G.stabilityWeight v := Finset.sum_le_sum (fun v _ => by
        have hv := hs v
        omega)
  rw [G.stability_weight_sum hg] at hbound
  exact_mod_cast hbound

theorem edge_count_le_six (G : BoundaryGraph V E)
    (hg : G.GenusThreeEuler) (hs : G.Stable) : Fintype.card E ≤ 6 := by
  have hv := G.vertex_count_le_four hg hs
  unfold GenusThreeEuler at hg
  omega

/-- Integer ledger for the pointed-component deformation terms.
Its interpretation as moduli dimensions requires actual stable components. -/
theorem component_moduli_ledger (G : BoundaryGraph V E) (hg : G.GenusThreeEuler) :
    (∑ v, (3 * (G.componentGenus v : ℤ) - 3 + (G.valence v : ℤ))) =
      6 - (Fintype.card E : ℤ) := by
  have hh := G.handshake_int
  have he := G.genus_three_euler_int hg
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- The Riemann--Roch Euler terms for the normalization bicanonical
line, minus one node-fiber matching per edge, total six. This proves the
integer bookkeeping; it does not identify those terms with H0 dimensions. -/
theorem normalization_bicanonical_ledger (G : BoundaryGraph V E)
    (hg : G.GenusThreeEuler) :
    (∑ v, (3 * (G.componentGenus v : ℤ) - 3 + 2 * (G.valence v : ℤ))) -
      (Fintype.card E : ℤ) = 6 := by
  have hh := G.handshake_int
  have he := G.genus_three_euler_int hg
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

omit [Fintype V] in
theorem stable_rational_valence (G : BoundaryGraph V E) (hs : G.Stable)
    (v : V) (hv : G.componentGenus v = 0) : 3 ≤ G.valence v := by
  have hh := hs v
  unfold stabilityWeight at hh
  rw [hv] at hh
  norm_num at hh
  omega

omit [Fintype V] in
theorem stable_elliptic_valence (G : BoundaryGraph V E) (hs : G.Stable)
    (v : V) (hv : G.componentGenus v = 1) : 1 ≤ G.valence v := by
  have hh := hs v
  unfold stabilityWeight at hh
  rw [hv] at hh
  norm_num at hh
  omega

omit [Fintype V] in
/-- Degree of the Serre-dual line to omega_component^2(2D) is negative
on every stable component. Applying Serre duality still requires geometry. -/
theorem bicanonical_dual_degree_negative (G : BoundaryGraph V E) (hs : G.Stable)
    (v : V) : 2 - 2 * (G.componentGenus v : ℤ) - 2 * (G.valence v : ℤ) < 0 := by
  have hh := hs v
  unfold stabilityWeight at hh
  omega

omit [Fintype V] in
/-- Evaluation at all incident branches has kernel omega_component^2(D).
Its Serre-dual degree is minus the stability weight. The negative-degree
criterion needed for evaluation surjectivity is therefore automatic numerically. -/
theorem evaluation_kernel_dual_degree_negative (G : BoundaryGraph V E)
    (hs : G.Stable) (v : V) :
    2 - 2 * (G.componentGenus v : ℤ) - (G.valence v : ℤ) < 0 := by
  have hh := hs v
  unfold stabilityWeight at hh
  omega

omit [Fintype V] in
theorem component_moduli_terms_nonnegative (G : BoundaryGraph V E)
    (hs : G.Stable) (v : V) :
    0 ≤ 3 * (G.componentGenus v : ℤ) - 3 + (G.valence v : ℤ) := by
  have hh := hs v
  unfold stabilityWeight at hh
  omega

omit [Fintype V] in
theorem bicanonical_euler_terms_positive (G : BoundaryGraph V E)
    (hs : G.Stable) (v : V) :
    0 < 3 * (G.componentGenus v : ℤ) - 3 + 2 * (G.valence v : ℤ) := by
  have hh := hs v
  unfold stabilityWeight at hh
  omega

end BoundaryGraph

/-- Rational components need at least two branches for H1 of
omega^2(2D) to vanish by the negative-dual-degree criterion. Stability
requires three, which also handles evaluation at every branch. -/
theorem rational_bicanonical_dual_degree_criterion (n : ℕ) :
    ((2 : ℤ) - 2 * (n : ℤ) < 0) ↔ 2 ≤ n := by omega

/-- For an elliptic component this criterion requires a nonempty divisor.
The unpointed smooth elliptic case is excluded by stability. -/
theorem elliptic_bicanonical_dual_degree_criterion (n : ℕ) :
    (-2 * (n : ℤ) < 0) ↔ 1 ≤ n := by omega

section Matching
variable {E K : Type*} [Fintype E] [Field K]

/-- Matching the two normalized node-fiber coordinates of each edge.
These are fiber values, not yet sections on actual curve components. -/
def nodeMatching : (E × Fin 2 → K) →ₗ[K] (E → K) where
  toFun x e := x (e, 0) - x (e, 1)
  map_add' x y := by ext e; simp; ring
  map_smul' a x := by ext e; simp [mul_sub]

def nodeMatchingLift (y : E → K) : E × Fin 2 → K :=
  fun p => if p.2 = 0 then y p.1 else 0

omit [Fintype E] in
/-- A concrete right inverse proves that the matching conditions on
the full node-fiber space are independent. -/
theorem nodeMatching_right_inverse (y : E → K) :
    nodeMatching (nodeMatchingLift y) = y := by
  ext e
  simp [nodeMatching, nodeMatchingLift]

omit [Fintype E] in
theorem nodeMatching_surjective : Function.Surjective (nodeMatching (E := E) (K := K)) :=
  fun y => ⟨nodeMatchingLift y, nodeMatching_right_inverse y⟩

/-- Exactly one independent node-fiber condition per edge, with its rank
derived from the constructed right inverse. -/
theorem nodeMatching_rank :
    Module.finrank K (LinearMap.range (nodeMatching (E := E) (K := K))) = Fintype.card E := by
  rw [LinearMap.range_eq_top.mpr nodeMatching_surjective, finrank_top]
  exact Module.finrank_pi K (ι := E)

omit [Fintype E] in
/-- A geometric component-evaluation map must still be supplied. If it
is surjective, composition with the concrete matching map is surjective. -/
theorem nodeMatching_composite_surjective {S : Type*} [AddCommGroup S] [Module K S]
    (ev : S →ₗ[K] (E × Fin 2 → K)) (hev : Function.Surjective ev) :
    Function.Surjective ((nodeMatching (E := E) (K := K)).comp ev) :=
  nodeMatching_surjective.comp hev

end Matching
end ArithCoh.Parshin.PrymM3
