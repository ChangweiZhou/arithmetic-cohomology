module
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Lean.Elab.Tactic.Omega

/-!
# Finite syzygy projectivity with every terminal kernel retained

This is the local algebra step for TAIL1. The indexing is exactly S3B's:
K(0) is the original object and row j is 0 → K(j+1) → E(j) → K(j) → 0.
The projective-dimension hypothesis is to be supplied by the actual regular-
sequence resolution, and the rows by the actual affine restriction of S3B.
This auxiliary theorem does not assert that those geometric identifications
have already been constructed. It proves projectivity of K(c), not its
vanishing; that terminal object and its dual must remain in TAIL2.
-/

@[expose] public section
open CategoryTheory
namespace ArithCoh.SerreLambda
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Dimension drops one at each genuine short-exact projective presentation.
At depth c the actual terminal kernel is projective, without replacing it by zero. -/
theorem finiteSyzygy_projective (c : ℕ) (K : ℕ → C) (S : ℕ → ShortComplex C)
    (hleft : ∀ j, (S j).X₁ = K (j+1))
    (hright : ∀ j, (S j).X₃ = K j)
    (hexact : ∀ j, j < c → (S j).ShortExact)
    (hprojective : ∀ j, j < c → Projective (S j).X₂)
    (hbase : HasProjectiveDimensionLE (K 0) c) : Projective (K c) := by
  have hbound : ∀ j, j ≤ c → HasProjectiveDimensionLT (K j) (c+1-j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using hbase
    | succ j ih =>
      intro hj
      have hjc : j < c := by omega
      letI : Projective (S j).X₂ := hprojective j hjc
      have hmid : HasProjectiveDimensionLT (S j).X₂ (c-j) :=
        hasProjectiveDimensionLT_of_ge (S j).X₂ 1 (c-j) (by omega)
      have hprev : HasProjectiveDimensionLT (S j).X₃ ((c-j)+1) := by
        rw [hright]
        simpa only [show c+1-j = (c-j)+1 by omega] using ih (by omega)
      have hnext := (hexact j hjc).hasProjectiveDimensionLT_X₁ (c-j) hmid hprev
      simpa only [hleft, show c-j = c+1-(j+1) by omega] using hnext
  apply (projective_iff_hasProjectiveDimensionLT_one (K c)).mpr
  simpa using hbound c le_rfl

end ArithCoh.SerreLambda
