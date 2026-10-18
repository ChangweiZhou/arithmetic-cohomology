module

public import RequestProject.Archimedean.ThetaFamily.IntervalCommonRefinement
public import RequestProject.Archimedean.ThetaFamily.LocalAbelSubdivisionRefinement

/-!
# Constructed common adapted subdivisions

The sorted union of the actual breakpoints provides a common refinement. Each
fine segment inherits a genuine covering disk from a coarse segment. Thus the
refined data remain subordinate to the original continuous path, including
when some breakpoints repeat. Applying the checked refinement law twice proves
independence of every finite adapted subdivision and every chosen covering disk.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

/-- A finite sequence starting below an index and ending above it crosses that
index in one of its consecutive blocks. No strict monotonicity is required. -/
theorem exists_subdivision_covering_block (f : ℕ → ℕ) {j n : ℕ}
    (h0 : f 0 ≤ j) (hn : j < f n) :
    ∃ i, i < n ∧ f i ≤ j ∧ j < f (i + 1) := by
  revert hn
  induction n with
  | zero =>
    intro hn
    exact False.elim (Nat.not_lt_of_ge h0 hn)
  | succ n ih =>
    intro hn
    by_cases h : j < f n
    · obtain ⟨i, hi, hleft, hright⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hleft, hright⟩
    · exact ⟨n, Nat.lt_succ_self n, Nat.le_of_not_gt h, hn⟩

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local instance localAbelCommonPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- An actual common adapted subdivision is constructed from the two actual
subdivisions. Its disks are selected from the first subdivision, with the
required path containment proved from the breakpoint inequalities. -/
theorem AbelPathSubdivision.exists_common_refinement
    {p q : ComplexRationalPoint C σ} {γ : Path p q}
    (S T : AbelPathSubdivision C σ hSmooth γ) :
    ∃ (U : AbelPathSubdivision C σ hSmooth γ) (f g : ℕ → ℕ),
      Monotone f ∧ Monotone g ∧ f 0 = 0 ∧ g 0 = 0 ∧
      f S.length = U.length ∧ g T.length = U.length ∧
      (∀ i ≤ S.length, U.time (f i) = S.time i) ∧
      (∀ j ≤ T.length, U.time (g j) = T.time j) := by
  classical
  obtain ⟨k, u, f, g, hu, hu0, huk, hf, hg, hf0, hg0, hfn, hgm, htf, htg⟩ :=
    intervalSubdivision_commonRefinement S.time T.time S.length T.length
      S.monotone T.monotone S.first T.first S.last T.last
  have hblock (j : Fin k) : ∃ i : Fin S.length, f i ≤ j ∧ (j : ℕ) < f (i + 1) := by
    obtain ⟨i, hi, hleft, hright⟩ := exists_subdivision_covering_block f
      (show f 0 ≤ (j : ℕ) by rw [hf0]; exact Nat.zero_le _)
      (show (j : ℕ) < f S.length by rw [hfn]; exact j.isLt)
    exact ⟨⟨i, hi⟩, hleft, hright⟩
  let block : Fin k → Fin S.length := fun j => (hblock j).choose
  have hleft (j : Fin k) : f (block j) ≤ j := (hblock j).choose_spec.1
  have hright (j : Fin k) : (j : ℕ) < f (block j + 1) := (hblock j).choose_spec.2
  let U : AbelPathSubdivision C σ hSmooth γ := {
    time := u
    length := k
    first := hu0
    last := huk
    monotone := hu
    disk := fun j => S.disk (block j)
    subordinate := by
      intro j z hz
      apply S.subordinate (block j)
      constructor
      · calc
          S.time (block j) = u (f (block j)) := (htf _ (block j).isLt.le).symm
          _ ≤ u j := hu (hleft j)
          _ ≤ z := hz.1
      · calc
          z ≤ u (j + 1) := hz.2
          _ ≤ u (f (block j + 1)) := hu (Nat.succ_le_of_lt (hright j))
          _ = S.time (block j + 1) := htf _ (Nat.succ_le_of_lt (block j).isLt) }
  exact ⟨U, f, g, hf, hg, hf0, hg0, hfn, hgm, htf, htg⟩

/-- Every two actual adapted sums agree. No common refinement or equality of
sums is an input: the refinement and all its geometric containment are built. -/
theorem AbelPathSubdivision.sum_eq
    {p q : ComplexRationalPoint C σ} {γ : Path p q}
    (S T : AbelPathSubdivision C σ hSmooth γ) : S.sum = T.sum := by
  obtain ⟨U, f, g, hf, hg, hf0, hg0, hfn, hgm, htf, htg⟩ := S.exists_common_refinement T
  exact (S.sum_eq_of_refinement U f hf hf0 hfn htf).symm.trans
    (T.sum_eq_of_refinement U g hg hg0 hgm htg)

end ArithCoh.Archimedean.ThetaFamily
