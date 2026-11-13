module

public import RequestProject.Archimedean.ThetaFamily.LocalAbelSubdivisionBlocks

/-!
# Refinement invariance of actual finite Abel sums

A monotone map of breakpoint indices exhibits a genuine finite refinement.
Every fine block lies in its original coarse disk. The already checked block
comparison and finite telescoping prove equality of the actual sums.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance localAbelRefinementPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- A genuine ordered refinement preserves the constructed Abel sum.
The disks of the fine subdivision are arbitrary actual subordinate disks. -/
theorem AbelPathSubdivision.sum_eq_of_refinement
    {p q : ComplexRationalPoint C σ} {γ : Path p q}
    (S T : AbelPathSubdivision C σ hSmooth γ)
    (f : ℕ → ℕ) (hf : Monotone f) (hf0 : f 0 = 0)
    (hfn : f S.length = T.length)
    (ht : ∀ i ≤ S.length, T.time (f i) = S.time i) : T.sum = S.sum := by
  let G : ℕ → (Forms →ₗ[ℂ] ℂ) := fun n => ∑ j ∈ Finset.range n, T.segmentValue j
  have hstep (k : Fin S.length) :
      G (f (k + 1)) - G (f k) = S.segmentIncrement k := by
    have hkn : (k : ℕ) + 1 ≤ S.length := Nat.succ_le_of_lt k.isLt
    have hfb : f (k + 1) ≤ T.length := hfn ▸ hf hkn
    have hD : MapsTo γ (Icc (T.time (f k)) (T.time (f (k + 1))))
        ((S.disk k).domain C σ hSmooth) := by
      intro z hz
      apply S.subordinate k
      simpa only [ht k k.isLt.le, ht (k + 1) hkn] using hz
    have hblock := T.block_sum_eq_chartIncrement (S.disk k)
      (hf (Nat.le_succ k)) hfb hD
    have hsum : (∑ j ∈ Finset.Ico (f k) (f (k + 1)), T.segmentValue j) =
        G (f (k + 1)) - G (f k) :=
      Finset.sum_Ico_eq_sub (fun j => T.segmentValue j) (hf (Nat.le_succ k))
    simpa only [ht k k.isLt.le, ht (k + 1) hkn] using hsum.symm.trans hblock
  calc
    T.sum = G T.length := T.sum_eq_sum_range
    _ = G (f S.length) - G (f 0) := by
      rw [hfn, hf0]
      simp only [G, Finset.range_zero, Finset.sum_empty, sub_zero]
    _ = ∑ k : Fin S.length, (G (f (k + 1)) - G (f k)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => G (f (k + 1)) - G (f k)) S.length]
      exact (Finset.sum_range_sub (fun k => G (f k)) S.length).symm
    _ = ∑ k : Fin S.length, S.segmentIncrement k :=
      Finset.sum_congr rfl (fun k _ => hstep k)
    _ = S.sum := rfl

end ArithCoh.Archimedean.ThetaFamily
