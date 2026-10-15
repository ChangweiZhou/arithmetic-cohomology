module

public import RequestProject.Jorgenson.ForwardOriginalSpinCoverIndexCore
public import RequestProject.Jorgenson.ForwardSquareSpectrumIndexCore
public import RequestProject.Jorgenson.ForwardSquarePositiveHeatDefinitionsCore
public import Mathlib.Tactic.Linarith

/-! Original cover origin and zero-index cardinality, with every signed Fourier label retained.
Validation status belongs to a separate source-bound receipt. The count is a spectral multiplicity, not a canonical harmonic norm. -/

@[expose] public noncomputable section

open Set
open ArithCoh.Jorgenson.ForwardHeatZeta
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Every original x/y/diagonal covering has exactly one
harmonic zero frequency, the lattice origin. -/
theorem spinDoubleCoverEigenvalue_zero_iff
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : b ≠ 0)
    (p : ℤ × ℤ) :
    spinDoubleCoverEigenvalue c a b p.1 p.2 = 0 ↔
      p = (0,0) := by
  rcases p with ⟨r,n⟩
  cases c with
  | x =>
    change flatTorusEigenvalue a b ((r : ℝ)/2) (n : ℝ) = 0 ↔
      (r,n) = (0,0)
    rw [flatTorusEigenvalue_eq_zero_iff a b _ _ hb]
    constructor
    · rintro ⟨h1,h2⟩
      have hr : (r : ℝ) = 0 := by linarith
      have hrz : r = 0 := by exact_mod_cast hr
      have hnz : n = 0 := by exact_mod_cast h2
      simp [hrz,hnz]
    · intro h
      have h1 : r = 0 := congrArg Prod.fst h
      have h2 : n = 0 := congrArg Prod.snd h
      subst r; subst n
      simp
  | y =>
    change flatTorusEigenvalue a b (r : ℝ) ((n : ℝ)/2) = 0 ↔
      (r,n) = (0,0)
    rw [flatTorusEigenvalue_eq_zero_iff a b _ _ hb]
    constructor
    · rintro ⟨h1,h2⟩
      have hn : (n : ℝ) = 0 := by linarith
      have hrz : r = 0 := by exact_mod_cast h1
      have hnz : n = 0 := by exact_mod_cast hn
      simp [hrz,hnz]
    · intro h
      have h1 : r = 0 := congrArg Prod.fst h
      have h2 : n = 0 := congrArg Prod.snd h
      subst r; subst n
      simp
  | diagonal =>
    change flatTorusEigenvalue a b ((r : ℝ)/2)
      ((n : ℝ)-(r : ℝ)/2) = 0 ↔ (r,n)=(0,0)
    rw [flatTorusEigenvalue_eq_zero_iff a b _ _ hb]
    constructor
    · rintro ⟨h1,h2⟩
      have hr : (r : ℝ) = 0 := by linarith
      have hn : (n : ℝ) = 0 := by linarith
      have hrz : r = 0 := by exact_mod_cast hr
      have hnz : n = 0 := by exact_mod_cast hn
      simp [hrz,hnz]
    · intro h
      have h1 : r = 0 := congrArg Prod.fst h
      have h2 : n = 0 := congrArg Prod.snd h
      subst r; subst n
      simp

theorem spinDoubleCoverZeroIndex_card_one
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : b ≠ 0) :
    Nat.card (ZeroIndex (spinDoubleCoverIndexEigenvalue c a b)) = 1 := by
  letI : Unique (ZeroIndex (spinDoubleCoverIndexEigenvalue c a b)) :=
    { default := ⟨(0,0),
        (spinDoubleCoverEigenvalue_zero_iff c a b hb (0,0)).mpr rfl⟩
      uniq := fun p => Subtype.ext
        ((spinDoubleCoverEigenvalue_zero_iff c a b hb p.val).mp
          p.property) }
  exact Nat.card_unique

end ArithCoh.Jorgenson.ForwardFlatTorus
