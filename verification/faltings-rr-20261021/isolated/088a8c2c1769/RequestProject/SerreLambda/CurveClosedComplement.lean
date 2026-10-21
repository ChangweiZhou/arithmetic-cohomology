import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Mathlib.Tactic.NormNum

/- Private exact existing-source prefix. Only import/public-module compatibility headers differ; declaration bodies unchanged. Uncompiled pending receipt. -/


/-!
# Finite closed complements on one-dimensional noetherian spaces

The geometric content is kept separate from cohomology: a closed subset
missing every generic point of a noetherian sober curve is finite. The proof
uses the actual Krull dimension via chains of irreducible closed subsets.
This is the dimension-drop step needed after choosing the first affine open
of a projective fibre.
-/

section
noncomputable section

open Set TopologicalSpace Order

namespace ArithCoh.SerreLambda

variable {X : Type*} [TopologicalSpace X]

/-- Dimension at most one excludes a strict chain of three irreducible
closed subsets. -/
theorem no_three_irreducibleClosed_chain (hdim : topologicalKrullDim X ≤ 1)
    (A B C : IrreducibleCloseds X) (hAB : A < B) (hBC : B < C) : False := by
  let p : LTSeries (IrreducibleCloseds X) :=
    ((RelSeries.singleton {(a, b) : IrreducibleCloseds X × IrreducibleCloseds X | a < b}
      A).snoc B hAB).snoc C (by simpa using hBC)
  have h := p.length_le_krullDim
  change (2 : WithBot ℕ∞) ≤ topologicalKrullDim X at h
  have hbad : (2 : WithBot ℕ∞) ≤ 1 := h.trans hdim
  norm_num at hbad

variable [T0Space X] [QuasiSober X]

/-- An irreducible closed set missing all ambient generic points must be a
singleton when the ambient Krull dimension is at most one. -/
theorem irreducibleClosed_subsingleton_of_avoids_generics
    (hdim : topologicalKrullDim X ≤ 1) {Y : Set X}
    (hY : IsIrreducible Y) (hYc : IsClosed Y)
    (havoid : ∀ x ∈ genericPoints X, x ∉ Y) : Y.Subsingleton := by
  obtain ⟨D, hD, hYD⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible Y hY
  let B : IrreducibleCloseds X := ⟨Y, hY, hYc⟩
  let C : IrreducibleCloseds X :=
    ⟨D, hD.1, isClosed_of_mem_irreducibleComponents D hD⟩
  have hgen := hD.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents D hD)
  have hgenmem : hD.1.genericPoint ∈ genericPoints X := by
    change closure {hD.1.genericPoint} ∈ irreducibleComponents X
    rw [hgen.def]
    exact hD
  have hBC : B < C := by
    refine lt_of_le_of_ne hYD ?_
    intro hBC
    have hmem : hD.1.genericPoint ∈ Y := by
      change hD.1.genericPoint ∈ (B : Set X)
      rw [hBC]
      exact hgen.mem
    exact havoid _ hgenmem hmem
  have hclosure : ∀ x ∈ Y, closure ({x} : Set X) = Y := by
    intro x hx
    have hle : closure ({x} : Set X) ⊆ Y := closure_minimal (singleton_subset_iff.mpr hx) hYc
    by_contra hne
    let A : IrreducibleCloseds X :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hAB : A < B := by
      refine lt_of_le_of_ne hle ?_
      intro hAB
      exact hne (congrArg (fun Z : IrreducibleCloseds X => (Z : Set X)) hAB)
    exact no_three_irreducibleClosed_chain hdim A B C hAB hBC
  intro x hx y hy
  exact (isGenericPoint_def.mpr (hclosure x hx)).eq
    (isGenericPoint_def.mpr (hclosure y hy))

variable [NoetherianSpace X]

/-- The actual dimension-one finite-complement theorem. No cohomological
property appears in its assumptions or conclusion. -/
theorem finite_closed_of_avoids_generics (hdim : topologicalKrullDim X ≤ 1)
    {Z : Set X} (hZ : IsClosed Z) (havoid : ∀ x ∈ genericPoints X, x ∉ Z) : Z.Finite := by
  obtain ⟨S, hSf, hSc, hSi, hZS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have hsub : ∀ Y ∈ S, Y ⊆ Z := by
    intro Y hY
    rw [hZS]
    exact subset_sUnion_of_mem hY
  rw [hZS]
  apply hSf.sUnion
  intro Y hY
  exact (irreducibleClosed_subsingleton_of_avoids_generics hdim (hSi Y hY) (hSc Y hY)
    (fun x hx hy => havoid x hx (hsub Y hY hy))).finite

/-- Therefore an open containing all generic points of the actual curve has
a finite closed complement. -/
theorem finite_compl_of_contains_generics (hdim : topologicalKrullDim X ≤ 1)
    (U : Opens X) (hU : genericPoints X ⊆ U) : ((U : Set X)ᶜ).Finite :=
  finite_closed_of_avoids_generics hdim U.isOpen.isClosed_compl
    (fun x hx hxc => hxc (hU hx))

end ArithCoh.SerreLambda
