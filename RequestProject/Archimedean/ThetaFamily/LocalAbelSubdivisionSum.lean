module

public import RequestProject.Archimedean.ThetaFamily.LocalAbelDiskCover
public import Mathlib.Topology.Subpath

/-!
# Finite sums of the actual local Abel increments

An adapted subdivision exists for every actual continuous path. Its sum is
formed from the already constructed dual-valued chart increments. Independence
of subdivisions is a subsequent theorem; this owner does not choose a global
path integral or a period subgroup.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance localAbelSumPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Finite geometric subdivision data, with the literal path and disk domains. -/
structure AbelPathSubdivision {p q : ComplexRationalPoint C σ} (γ : Path p q) where
  time : ℕ → Set.Icc (0 : ℝ) 1
  length : ℕ
  first : time 0 = 0
  last : time length = 1
  monotone : Monotone time
  disk : Fin length → AbelChartDisk C σ hSmooth
  subordinate : ∀ k : Fin length,
    MapsTo γ (Icc (time k) (time (k + 1))) ((disk k).domain C σ hSmooth)

/-- These data are produced from the actual disk cover and compactness. -/
theorem abelPathSubdivision_nonempty {p q : ComplexRationalPoint C σ} (γ : Path p q) :
    Nonempty (AbelPathSubdivision C σ hSmooth γ) := by
  obtain ⟨t, n, h0, hn, hm, hs⟩ := exists_abelPathSubdivision C σ hSmooth γ
  exact ⟨{
    time := t
    length := n
    first := h0
    last := hn
    monotone := hm
    disk := fun k => (hs k k.isLt).choose
    subordinate := fun k => (hs k k.isLt).choose_spec }⟩

variable {C σ hSmooth}

/-- The original path's actual subpath lies in its chosen disk. -/
theorem AbelPathSubdivision.subpath_range {p q : ComplexRationalPoint C σ}
    {γ : Path p q} (S : AbelPathSubdivision C σ hSmooth γ) (k : Fin S.length) :
    range (γ.subpath (S.time k) (S.time (k + 1))) ⊆ (S.disk k).domain C σ hSmooth := by
  rw [γ.range_subpath_of_le _ _ (S.monotone (Nat.le_succ k))]
  rintro _ ⟨t, ht, rfl⟩
  exact S.subordinate k ht

/-- The literal endpoint increment on a chosen segment. -/
def AbelPathSubdivision.segmentIncrement {p q : ComplexRationalPoint C σ}
    {γ : Path p q} (S : AbelPathSubdivision C σ hSmooth γ) (k : Fin S.length) :
    Forms →ₗ[ℂ] ℂ :=
  localAbelChartIncrement C σ hSmooth (S.disk k).chart
    (S.disk k).positive (S.disk k).subordinate
    ((S.subpath_range k) (γ.subpath _ _).source_mem_range)
    ((S.subpath_range k) (γ.subpath _ _).target_mem_range)

/-- A finite sum in the actual complex dual, before subdivision independence. -/
def AbelPathSubdivision.sum {p q : ComplexRationalPoint C σ}
    {γ : Path p q} (S : AbelPathSubdivision C σ hSmooth γ) : Forms →ₗ[ℂ] ℂ :=
  ∑ k : Fin S.length, S.segmentIncrement k

end ArithCoh.Archimedean.ThetaFamily
