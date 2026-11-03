import RequestProject.Parshin.IndependentRegulator.CianiCharacters
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Explicit tensor-coordinate identification for the actual exterior-power
invariant subspace. This is rational linear algebra; no motive, cycle or
L-function realization is asserted. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Parshin.IndependentRegulator.Ciani

abbrev TripleIndex := (Fin 2 × Fin 2) × Fin 2
abbrev V := Fin 2 → ℚ
abbrev TripleTensor := (V ⊗[ℚ] V) ⊗[ℚ] V

local instance tensorIndexFintype : Fintype Index :=
  Fintype.ofFinset ((Finset.univ : Finset (Fin 6)).powersetCard 3)
    (by intro s; simp [Set.powersetCard])

theorem character_add : ∀ g h : G, ∀ b : Fin 3,
    character (g+h) b.val = character g b.val*character h b.val := by decide +kernel

theorem action_zero : action (0 : G) = LinearMap.id := by
  ext x i
  simp [action, character, sign]

theorem action_comp (g h : G) : action (g+h) = (action g).comp (action h) := by
  apply LinearMap.ext
  intro x
  funext i
  change character (g+h) (i.val/2)*x i =
    character g (i.val/2)*(character h (i.val/2)*x i)
  rw [character_add g h ⟨i.val/2, by omega⟩]
  ring

def crossSet (i : TripleIndex) : Finset (Fin 6) :=
  {⟨i.1.1.val, by omega⟩, ⟨2+i.1.2.val, by omega⟩, ⟨4+i.2.val, by omega⟩}

theorem crossSet_card (i : TripleIndex) : (crossSet i).card = 3 := by
  rcases i with ⟨⟨a,b⟩,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

def crossIndex (i : TripleIndex) : {s : Index // good s} :=
  ⟨⟨crossSet i, crossSet_card i⟩, by
    apply (invariant_index_classification _).2
    rcases i with ⟨⟨a,b⟩,c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide⟩

theorem crossIndex_bijective : Function.Bijective crossIndex := by decide +kernel

def crossEquiv : TripleIndex ≃ {s : Index // good s} :=
  Equiv.ofBijective crossIndex crossIndex_bijective

def tensorBasis : Module.Basis TripleIndex ℚ TripleTensor :=
  ((Pi.basisFun ℚ (Fin 2)).tensorProduct (Pi.basisFun ℚ (Fin 2))).tensorProduct
    (Pi.basisFun ℚ (Fin 2))

/-- The eight invariant exterior coordinates correspond to the eight tensor
basis coordinates with one index from each two-dimensional eigenspace. -/
def invariantTripleTensorEquiv : fixedWedge ≃ₗ[ℚ] TripleTensor :=
  fixedWedgeEquiv.trans ((Finsupp.domLCongr crossEquiv.symm).trans tensorBasis.repr.symm)

theorem triple_tensor_finrank : Module.finrank ℚ TripleTensor = 8 := by
  rw [Module.finrank_eq_card_basis tensorBasis]
  norm_num [Fintype.card_prod]

/-- The six-dimensional representation has no fixed vectors. This is the
linear-algebra input for excluding invariant Lefschetz vectors; the actual
Lefschetz injection and primitive quotient still require geometric realization. -/
theorem h_fixed_is_zero (x : H) (fixed : ∀ g : G, action g x = x) : x = 0 := by
  ext i
  have ha := congrFun (fixed (1,0)) i
  have hb := congrFun (fixed (0,1)) i
  fin_cases i <;> norm_num [action, character, sign] at ha hb ⊢ <;> linarith

end ArithCoh.Parshin.IndependentRegulator.Ciani
