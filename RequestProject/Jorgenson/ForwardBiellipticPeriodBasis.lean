module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Int.DivMod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Exact Humbert period coordinates and integer theta index bijection

An adapted block [[B,-B/2],[-B/2,(B+D)/4]] has Schur
complement D/4 and imaginary determinant Im(B)*Im(D)/4.
The first-factor S transform gives off-diagonal -1/2.
The A/B-cycle assertion c=-B/2 for the concrete curve is NOT
claimed here; the actual homology calculation remains outstanding.
Draft Lean: uncompiled, no new sorry or axiom declarations.
-/

@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.ForwardHumbert

def adaptedOffdiagonal (B : ℂ) : ℂ := -B / 2
def adaptedNormalPeriod (B D : ℂ) : ℂ := (B + D) / 4

theorem adaptedSchur_eq (B D : ℂ) (hB : B ≠ 0) :
    adaptedNormalPeriod B D -
       (adaptedOffdiagonal B) ^ 2 / B = D / 4 := by
  unfold adaptedNormalPeriod adaptedOffdiagonal
  field_simp [hB] <;> ring

theorem adapted_S_offdiagonal (B : ℂ) (hB : B ≠ 0) :
    adaptedOffdiagonal B / B = -(1 / 2 : ℂ) := by
  unfold adaptedOffdiagonal
  field_simp [hB] <;> ring

def adaptedImagDet (a y : ℝ) : ℝ :=
  a * ((a + y) / 4) - (a / 2) ^ 2

theorem adaptedImagDet_eq (a y : ℝ) :
    adaptedImagDet a y = a * y / 4 := by
  unfold adaptedImagDet
  ring

theorem adaptedImagDet_pos (a y : ℝ)
    (ha : 0 < a) (hy : 0 < y) : 0 < adaptedImagDet a y := by
  rw [adaptedImagDet_eq]
  positivity

/-- Even n = 2k, m=l+k; odd n=2k+1, m=l+k+1.
This includes negative integers via Euclidean division. -/
def parityLatticeEquiv : Sum (ℤ × ℤ) (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := fun s =>
    match s with
    | .inl p => (p.1 + p.2, 2 * p.2)
    | .inr p => (p.1 + p.2 + 1, 2 * p.2 + 1)
  invFun := fun p =>
    if p.2 % 2 = 0 then
      .inl (p.1 - p.2 / 2, p.2 / 2)
    else
      .inr (p.1 - p.2 / 2 - 1, p.2 / 2)
  left_inv := by
    intro s
    cases s with
    | inl p =>
        rcases p with ⟨l, k⟩
        dsimp
        split_ifs with h
        · apply congrArg Sum.inl
          apply Prod.ext <;> omega
        · omega
    | inr p =>
        rcases p with ⟨l, k⟩
        dsimp
        split_ifs with h
        · omega
        · apply congrArg Sum.inr
          apply Prod.ext <;> omega
  right_inv := by
    intro p
    rcases p with ⟨m, n⟩
    dsimp
    split_ifs <;> dsimp <;> apply Prod.ext <;> omega

theorem parityLatticeEquiv_even (l k : ℤ) :
    parityLatticeEquiv (Sum.inl (l,k)) = (l+k, 2*k) := rfl

theorem parityLatticeEquiv_odd (l k : ℤ) :
    parityLatticeEquiv (Sum.inr (l,k)) = (l+k+1, 2*k+1) := rfl

end ArithCoh.Jorgenson.ForwardHumbert

