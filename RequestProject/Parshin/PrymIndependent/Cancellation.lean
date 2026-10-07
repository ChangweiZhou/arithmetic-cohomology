module
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section

namespace ArithCoh.Parshin.PrymIndependent

/-- Eight integral branches with fixed pairwise 11-adic orders. -/
def cancellationRoots (n : ℕ) : Fin 8 → ℤ :=
  ![0,1,2,-1+11^n,3,4,5,6]

def cancellationResidues : Fin 8 → ZMod 11 := ![0,1,2,-1,3,4,5,6]

theorem cancellationResidues_injective : Function.Injective cancellationResidues := by decide

theorem cancellationRoots_residue (n : ℕ) (hn : 0<n) (i : Fin 8) :
    (cancellationRoots n i : ZMod 11)=cancellationResidues i := by
  have h11 : (11 : ZMod 11)=0 := by decide
  fin_cases i <;> simp [cancellationRoots,cancellationResidues,h11,hn.ne']

theorem cancellationRoots_distinct (n : ℕ) (hn : 0<n) :
    Function.Injective (cancellationRoots n) := by
  intro i j hij
  apply cancellationResidues_injective
  rw [←cancellationRoots_residue n hn i,←cancellationRoots_residue n hn j,hij]

/-- Every off-diagonal branch difference is an 11-adic unit, for every n>0. -/
theorem cancellationRoots_pair_order (n : ℕ) (hn : 0<n) (i j : Fin 8) (hij : i≠j) :
    padicValInt 11 (cancellationRoots n i-cancellationRoots n j)=0 := by
  apply padicValInt.eq_zero_of_not_dvd
  rintro ⟨k,hk⟩
  have h11 : (11 : ZMod 11)=0 := by decide
  have hz : ((cancellationRoots n i-cancellationRoots n j : ℤ) : ZMod 11)=0 := by
    rw [hk]
    simp [h11]
  rw [Int.cast_sub,cancellationRoots_residue n hn i,cancellationRoots_residue n hn j] at hz
  exact hij (cancellationResidues_injective (sub_eq_zero.mp hz))

/-- A polynomial matrix whose determinant has arbitrarily high order
despite the identical branch-distance data. It is not the Prym packet. -/
def cancellationMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1,1;cancellationRoots n 2+cancellationRoots n 3,
    cancellationRoots n 0+cancellationRoots n 1]

theorem cancellationMatrix_det (n : ℕ) :
    (cancellationMatrix n).det=-(11:ℤ)^n := by
  simp [cancellationMatrix,Matrix.det_fin_two,cancellationRoots]
  ring

theorem cancellationMatrix_order (n : ℕ) :
    padicValInt 11 (cancellationMatrix n).det=n := by
  letI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [cancellationMatrix_det]
  simp [padicValInt,Int.natAbs_pow,padicValNat.prime_pow]

/-- Totalized distance-order data; its diagonal is zero by the convention
in padicValInt. All relevant off-diagonal differences are nonzero. -/
def cancellationOrderData (n : ℕ) : Fin 8 → Fin 8 → ℕ :=
  fun i j => padicValInt 11 (cancellationRoots n i-cancellationRoots n j)

theorem cancellationOrderData_eq_zero (n : ℕ) (hn : 0<n) :
    cancellationOrderData n=fun _ _ => 0 := by
  funext i j
  by_cases hij : i=j
  · subst j; simp [cancellationOrderData]
  · exact cancellationRoots_pair_order n hn i j hij

/-- Even for this explicit one-parameter family, no function of branch
distance orders alone recovers the polynomial determinant order. -/
theorem determinant_order_not_determined_by_branch_orders :
    ¬∃ F : (Fin 8 → Fin 8 → ℕ) → ℕ,
      ∀ n : ℕ, 0<n → padicValInt 11 (cancellationMatrix n).det=F (cancellationOrderData n) := by
  rintro ⟨F,hF⟩
  have h1 := hF 1 (by omega)
  have h2 := hF 2 (by omega)
  rw [cancellationMatrix_order,cancellationOrderData_eq_zero 1 (by omega)] at h1
  rw [cancellationMatrix_order,cancellationOrderData_eq_zero 2 (by omega)] at h2
  omega

end ArithCoh.Parshin.PrymIndependent
