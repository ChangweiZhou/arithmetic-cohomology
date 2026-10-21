import TemperedFundamentalGroups.Setup.Valuation
import TemperedFundamentalGroups.SemistableReduction.Gauss

/-!
# Two actual valuation extensions on a curve function field

An actual `K`-embedding of `K(X)` into the same field `L` produces two
different valuation subrings of `L` over a nontrivial valuation subring `O`
of `K`. They extend the original Gauss valuation rings of radii one and
`O.valuation a`, where `a` is a given nonzero topologically nilpotent base
element. They are distinguished already by the ORIGINAL rational function
`X⁻¹`. The external `K`-algebra structure is unchanged.

This is DRAFT source pending the serialized checker; no compiler was run.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.LocalTemperedDistinctValuations
open SemistableReduction Polynomial

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- Every original function-field embedding has at least two different
valuation extensions over `O`, with no norm or rank assumption on `L`. -/
theorem exists_distinct_extensions (O : ValuationSubring K)
    (phi : RatFunc K →ₐ[K] L) (a : K) (ha0 : a ≠ 0) (ha1 : O.valuation a < 1) :
    ∃ W₀ W₁ : ValuationSubring L,
      W₀.comap (algebraMap K L) = O ∧
      W₁.comap (algebraMap K L) = O ∧ W₀ ≠ W₁ := by
  letI : Algebra (RatFunc K) L := phi.toRingHom.toAlgebra
  letI : IsScalarTower K (RatFunc K) L :=
    IsScalarTower.of_algebraMap_eq fun k => (phi.commutes k).symm
  have haV : O.valuation a ≠ 0 := (O.valuation.ne_zero_iff).mpr ha0
  let r : O.ValueGroupˣ := Units.mk0 (O.valuation a) haV
  let G (s : O.ValueGroupˣ) : ValuationSubring (RatFunc K) :=
    (gaussRat O.valuation (0 : K) s).valuationSubring
  have hX (s : O.ValueGroupˣ) :
      gaussRat O.valuation (0 : K) s (RatFunc.X : RatFunc K) = (s : O.ValueGroup) := by
    change gaussRat O.valuation (0 : K) s
      (algebraMap K[X] (RatFunc K) Polynomial.X) = _
    rw [gaussRat_algebraMap]
    simp [gauss_apply]
  have hGbase (s : O.ValueGroupˣ) :
      (G s).comap (algebraMap K (RatFunc K)) = O := by
    ext k
    change gaussRat O.valuation (0 : K) s (algebraMap K (RatFunc K) k) ≤ 1 ↔ k ∈ O
    rw [gaussRat_algebraMap_C, O.valuation_le_one_iff]
  have hGne : G 1 ≠ G r := by
    intro h
    have h₀ : (RatFunc.X : RatFunc K)⁻¹ ∈ G 1 := by
      change gaussRat O.valuation (0 : K) 1 ((RatFunc.X : RatFunc K)⁻¹) ≤ 1
      rw [map_inv₀, hX]
      simp
    have h₁ : (RatFunc.X : RatFunc K)⁻¹ ∉ G r := by
      change ¬gaussRat O.valuation (0 : K) r ((RatFunc.X : RatFunc K)⁻¹) ≤ 1
      rw [map_inv₀, hX]
      change ¬(O.valuation a)⁻¹ ≤ 1
      exact not_le.mpr ((one_lt_inv₀ (zero_lt_iff.mpr haV)).mpr ha1)
    exact h₁ (h ▸ h₀)
  obtain ⟨W₀, hW₀⟩ :=
    TemperedFundamentalGroups.ValuationSubring.exists_comap_eq (Ω := L) (G 1)
  obtain ⟨W₁, hW₁⟩ :=
    TemperedFundamentalGroups.ValuationSubring.exists_comap_eq (Ω := L) (G r)
  refine ⟨W₀, W₁, ?_, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_eq K (RatFunc K) L,
      ←ValuationSubring.comap_comap, hW₀, hGbase]
  · rw [IsScalarTower.algebraMap_eq K (RatFunc K) L,
      ←ValuationSubring.comap_comap, hW₁, hGbase]
  · intro h
    exact hGne (hW₀.symm.trans ((congrArg
      (fun W : ValuationSubring L => W.comap (algebraMap (RatFunc K) L)) h).trans hW₁))

end Iut.SourceFaithful.LocalTemperedDistinctValuations

#print axioms Iut.SourceFaithful.LocalTemperedDistinctValuations.exists_distinct_extensions
