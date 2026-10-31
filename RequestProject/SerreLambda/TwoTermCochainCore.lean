module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso

/-! Exact original two-term cochain carrier, without the geometric Cech imports. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject

namespace ArithCoh.SerreLambda

universe u
variable {R : Type u} [CommRing R]
  {P0 P1 : Type u} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1]

/-- A literal two-term cochain complex in degrees zero and one. -/
def twoTermCochainX (P0 P1 : ModuleCat.{u} R) : ℕ → ModuleCat.{u} R
  | 0 => P0
  | 1 => P1
  | _ + 2 => 0

def twoTermCochainD (d : P0 →ₗ[R] P1) :
    ∀ q, twoTermCochainX (ModuleCat.of R P0) (ModuleCat.of R P1) q ⟶
      twoTermCochainX (ModuleCat.of R P0) (ModuleCat.of R P1) (q + 1)
  | 0 => ModuleCat.ofHom d
  | _ + 1 => 0

def twoTermCochain (d : P0 →ₗ[R] P1) : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of _ (twoTermCochainD d) (fun q => by
    cases q <;> simp [twoTermCochainD])

@[simp] theorem twoTermCochain_d_zero (d : P0 →ₗ[R] P1) :
    (twoTermCochain d).d 0 1 = ModuleCat.ofHom d := by
  simp [twoTermCochain, CochainComplex.of, twoTermCochainD]

@[simp] theorem twoTermCochain_d_succ (d : P0 →ₗ[R] P1) (q : ℕ) :
    (twoTermCochain d).d (q + 1) (q + 2) = 0 := by
  simp [twoTermCochain, CochainComplex.of, twoTermCochainD]

end ArithCoh.SerreLambda
