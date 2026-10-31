import Mathlib.Topology.Connected.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Fibre connectedness: the two formal end steps (N13 / H03 "connected fibres")

* `chain_of_isPreconnected`: a preconnected set covered by finitely many nonempty closed subsets
  (the components of a closed fibre) has any two of them joined by a chain of distinct ones
  meeting consecutively — the combinatorial form `FaltingsHodgeFibreConnected` asks for, once
  "meeting ⇒ positive local length" is supplied.
* `subalgebra_eq_bot_of_finite`: a finite `O_K`-subalgebra of `K` is `O_K` (the last step of
  `H⁰(X, O_X) = O_K`).

The middle step (Zariski connectedness: `H⁰(X,O_X) = O_K` ⇒ closed fibres connected, via the
theorem on formal functions) is open; see docs/FALTINGS_NOETHER_MODULI_ROWS.md.
-/

set_option autoImplicit false

namespace ArithCoh.Deligne.Noether

/-- **Connected ⇒ chain of meeting components.** A preconnected set `S` covered by finitely many
nonempty closed subsets `Z i ⊆ S`: any two indices are joined by a chain of distinct indices
whose sets meet consecutively. -/
theorem chain_of_isPreconnected {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    (S : Set X) (Z : ι → Set X) (hcl : ∀ i, IsClosed (Z i)) (hsub : ∀ i, Z i ⊆ S)
    (hne : ∀ i, (Z i).Nonempty) (hcov : S ⊆ ⋃ i, Z i) (hS : IsPreconnected S) (i j : ι) :
    Relation.ReflTransGen (fun a b : ι => a ≠ b ∧ (Z a ∩ Z b).Nonempty) i j := by
  classical
  set R : ι → ι → Prop := fun a b => a ≠ b ∧ (Z a ∩ Z b).Nonempty
  set T : Set ι := {k | Relation.ReflTransGen R i k}
  by_contra hj
  have hT : ∀ k l, k ∈ T → l ∉ T → (Z k ∩ Z l) = ∅ := by
    intro k l hk hl
    by_contra hkl
    apply hl
    have hkl' : k ≠ l := fun h => hl (h ▸ hk)
    exact Relation.ReflTransGen.tail hk ⟨hkl', Set.nonempty_iff_ne_empty.mpr hkl⟩
  let U : Set X := ⋃ k ∈ T, Z k
  let V : Set X := ⋃ k ∈ Tᶜ, Z k
  have hU : IsClosed U := (Set.toFinite T).isClosed_biUnion fun k _ => hcl k
  have hV : IsClosed V := (Set.toFinite Tᶜ).isClosed_biUnion fun k _ => hcl k
  have hUV : S ⊆ U ∪ V := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov hx)
    by_cases hkT : k ∈ T
    · exact Or.inl (Set.mem_biUnion hkT hk)
    · exact Or.inr (Set.mem_biUnion hkT hk)
  obtain ⟨x, hx⟩ := hne i
  obtain ⟨y, hy⟩ := hne j
  obtain ⟨z, -, hzU, hzV⟩ := isPreconnected_closed_iff.mp hS U V hU hV hUV
    ⟨x, hsub i hx, Set.mem_biUnion (Relation.ReflTransGen.refl : i ∈ T) hx⟩
    ⟨y, hsub j hy, Set.mem_biUnion (hj : j ∈ Tᶜ) hy⟩
  obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.mp hzU
  obtain ⟨l, hl, hzl⟩ := Set.mem_iUnion₂.mp hzV
  have := hT k l hk hl
  exact (Set.eq_empty_iff_forall_notMem.mp this) z ⟨hzk, hzl⟩

/-- **`H⁰(X, O_X) = O_K`, last step.** Over an integrally closed domain `R` with fraction field
`K`, an `R`-subalgebra of `K` that is a finite `R`-module is `R` itself. (Applied to
`H⁰(X,O_X) ⊆ H⁰(X_K,O) = K`, finite by properness.) -/
theorem subalgebra_eq_bot_of_finite {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R] (B : Subalgebra R K)
    [Module.Finite R B] : B = ⊥ := by
  refine eq_bot_iff.mpr fun b hb => ?_
  have hint : IsIntegral R (⟨b, hb⟩ : B) := Algebra.IsIntegral.isIntegral _
  have hint' : IsIntegral R b := by
    simpa using hint.map B.val
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  exact ⟨r, hr⟩

end ArithCoh.Deligne.Noether
