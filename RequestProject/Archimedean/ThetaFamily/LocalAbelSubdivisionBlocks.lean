module

public import RequestProject.Archimedean.ThetaFamily.LocalAbelSubdivisionTelescoping
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Consecutive blocks of actual Abel subdivision increments

For a block whose path image lies in one actual disk, chart independence
moves every segment into that disk, and the finite sum telescopes. This is
used to compare a subdivision with its finite ordered refinements.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance localAbelBlocksPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Extend the finite list by zero, only for finite-sum algebra. -/
def AbelPathSubdivision.segmentValue {p q : ComplexRationalPoint C σ}
    {γ : Path p q} (S : AbelPathSubdivision C σ hSmooth γ) (k : ℕ) : Forms →ₗ[ℂ] ℂ :=
  if hk : k < S.length then S.segmentIncrement ⟨k, hk⟩ else 0

theorem AbelPathSubdivision.segmentValue_eq {p q : ComplexRationalPoint C σ}
    {γ : Path p q} (S : AbelPathSubdivision C σ hSmooth γ) {k : ℕ} (hk : k < S.length) :
    S.segmentValue k = S.segmentIncrement ⟨k, hk⟩ := dif_pos hk

theorem AbelPathSubdivision.sum_eq_sum_range {p q : ComplexRationalPoint C σ}
    {γ : Path p q} (S : AbelPathSubdivision C σ hSmooth γ) :
    S.sum = ∑ k ∈ Finset.range S.length, S.segmentValue k := by
  calc
    S.sum = ∑ k : Fin S.length, S.segmentValue k :=
      Finset.sum_congr rfl (fun k _ => (S.segmentValue_eq k.isLt).symm)
    _ = _ := Fin.sum_univ_eq_sum_range (fun k => S.segmentValue k) S.length

/-- A consecutive block telescopes to its actual chart endpoint increment.
The block may be empty; individual segment disks need not be the same. -/
theorem AbelPathSubdivision.block_sum_eq_chartIncrement
    {p q : ComplexRationalPoint C σ} {γ : Path p q}
    (S : AbelPathSubdivision C σ hSmooth γ) (D : AbelChartDisk C σ hSmooth)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ S.length)
    (hD : MapsTo γ (Icc (S.time a) (S.time b)) (D.domain C σ hSmooth)) :
    (∑ k ∈ Finset.Ico a b, S.segmentValue k) =
      localAbelChartIncrement C σ hSmooth D.chart D.positive D.subordinate
        (hD ⟨le_rfl, S.monotone hab⟩) (hD ⟨S.monotone hab, le_rfl⟩) := by
  classical
  let F : ℕ → (Forms →ₗ[ℂ] ℂ) := fun k =>
    if hk : γ (S.time k) ∈ D.domain C σ hSmooth then
      localAbelDualLift C σ hSmooth D.chart D.positive D.subordinate
        ⟨(φ D.chart) (γ (S.time k)), hk.2⟩ else 0
  have hmem (k : ℕ) (hak : a ≤ k) (hkb : k ≤ b) :
      γ (S.time k) ∈ D.domain C σ hSmooth :=
    hD ⟨S.monotone hak, S.monotone hkb⟩
  have hF (k : ℕ) (hak : a ≤ k) (hkb : k ≤ b) :
      F k = localAbelDualLift C σ hSmooth D.chart D.positive D.subordinate
        ⟨(φ D.chart) (γ (S.time k)), (hmem k hak hkb).2⟩ := dif_pos (hmem k hak hkb)
  have hseg (k : ℕ) (hk : k ∈ Finset.Ico a b) :
      S.segmentValue k = F (k + 1) - F k := by
    obtain ⟨hak, hkb⟩ := Finset.mem_Ico.mp hk
    have hklen : k < S.length := lt_of_lt_of_le hkb hb
    have hsub : range (γ.subpath (S.time k) (S.time (k + 1))) ⊆
        D.domain C σ hSmooth := by
      rw [γ.range_subpath_of_le _ _ (S.monotone (Nat.le_succ k))]
      rintro _ ⟨t, ht, rfl⟩
      exact hD ⟨(S.monotone hak).trans ht.1,
        ht.2.trans (S.monotone (Nat.succ_le_of_lt hkb))⟩
    rw [S.segmentValue_eq hklen,
      hF (k + 1) (hak.trans (Nat.le_succ k)) (Nat.succ_le_of_lt hkb),
      hF k hak hkb.le]
    exact localAbelChartIncrement_eq_of_path C σ hSmooth
      (S.disk ⟨k, hklen⟩).chart D.chart (S.disk ⟨k, hklen⟩).positive D.positive
      (S.disk ⟨k, hklen⟩).subordinate D.subordinate
      (γ.subpath (S.time k) (S.time (k + 1))) (S.subpath_range ⟨k, hklen⟩) hsub
  calc
    (∑ k ∈ Finset.Ico a b, S.segmentValue k) =
      ∑ k ∈ Finset.Ico a b, (F (k + 1) - F k) := Finset.sum_congr rfl hseg
    _ = F b - F a := Finset.sum_Ico_sub F hab
    _ = _ := by
      rw [hF b hab le_rfl, hF a le_rfl hab]
      rfl

end ArithCoh.Archimedean.ThetaFamily
