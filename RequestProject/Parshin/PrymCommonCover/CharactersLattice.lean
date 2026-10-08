import RequestProject.Parshin.PrymCommonCover.Characters
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The actual integral Walsh lattice

The actual integer character matrix acts on the regular representation
`ℤ^G`. Its image is a constructed submodule. Matrix orthogonality proves
injectivity; the standard determinant-index theorem then computes the
cardinality of the actual quotient. No integral geometric cohomology
decomposition at dyadic places follows from this regular-representation
calculation.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace ArithCoh.Parshin.PrymCommonCover

/-- The actual Walsh homomorphism of integral regular representations. -/
def walshLatticeMap (g : ℕ) : (DeckGroup g → ℤ) →ₗ[ℤ] (DeckGroup g → ℤ) :=
  (walshMatrix g).mulVecLin

theorem walshMatrix_transpose (g : ℕ) : (walshMatrix g).transpose = walshMatrix g := by
  ext a h
  exact deckCharacter_symm g h a

theorem walshMatrix_square (g : ℕ) :
    walshMatrix g * walshMatrix g =
      (coverDegree g : ℤ) • (1 : Matrix (DeckGroup g) (DeckGroup g) ℤ) := by
  simpa only [walshMatrix_transpose] using walshMatrix_mul_transpose g

theorem walshLatticeMap_square (g : ℕ) (v : DeckGroup g → ℤ) :
    walshLatticeMap g (walshLatticeMap g v) = (coverDegree g : ℤ) • v := by
  change Matrix.mulVec (walshMatrix g) (Matrix.mulVec (walshMatrix g) v) =
    (coverDegree g : ℤ) • v
  rw [Matrix.mulVec_mulVec, walshMatrix_square, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- No determinant-unit or surjectivity claim over `ℤ` is needed. -/
theorem walshLatticeMap_injective (g : ℕ) : Function.Injective (walshLatticeMap g) := by
  intro x y hxy
  have hh := congrArg (walshLatticeMap g) hxy
  rw [walshLatticeMap_square, walshLatticeMap_square] at hh
  have hd : (coverDegree g : ℤ) ≠ 0 := by unfold coverDegree; positivity
  ext a
  have ha := congrFun hh a
  change (coverDegree g : ℤ) * x a = (coverDegree g : ℤ) * y a at ha
  exact mul_left_cancel₀ hd ha

/-- The actual character-row image sublattice. Symmetry makes rows and
columns give the same sublattice here. -/
def walshLattice (g : ℕ) : Submodule ℤ (DeckGroup g → ℤ) :=
  LinearMap.range (walshLatticeMap g)

def walshLatticeEquiv (g : ℕ) : (DeckGroup g → ℤ) ≃ₗ[ℤ] walshLattice g :=
  LinearEquiv.ofInjective (walshLatticeMap g) (walshLatticeMap_injective g)

theorem walshLatticeMap_det (g : ℕ) :
    LinearMap.det (walshLatticeMap g) = (walshMatrix g).det := by
  simpa only [walshLatticeMap, Matrix.toLin'_apply'] using
    LinearMap.det_toLin' (walshMatrix g)

/-- The cardinality concerns the constructed integral quotient, not just
the natural absolute value of a matrix determinant. -/
theorem walshLattice_quotient_card (g : ℕ) :
    Nat.card ((DeckGroup g → ℤ) ⧸ walshLattice g) = (walshMatrix g).det.natAbs := by
  have h := Submodule.natAbs_det_equiv (walshLattice g) (walshLatticeEquiv g)
  have he : (walshLattice g).subtype.comp
      (AddMonoidHom.toIntLinearMap
        (walshLatticeEquiv g : (DeckGroup g → ℤ) →+ walshLattice g)) = walshLatticeMap g := by
    ext v a
    rfl
  rw [he, walshLatticeMap_det] at h
  exact h.symm

/-- The actual sixty-four-character regular-representation lattice has
index `2^192`. Dyadic geometric lattices remain a separate problem. -/
theorem walsh64_lattice_quotient_card :
    Nat.card ((DeckGroup 3 → ℤ) ⧸ walshLattice 3) = 2 ^ 192 := by
  rw [walshLattice_quotient_card, walsh64_determinant_index]

end ArithCoh.Parshin.PrymCommonCover
