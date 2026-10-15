import RequestProject.Parshin.IntrinsicDescent.CertificateAlgebra
import Mathlib.GroupTheory.SpecificGroups.Alternating
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Deck
open Certificate
structure Element where
  index : Fin 12
  deriving DecidableEq, Fintype
def table : Fin 12 → Fin 12 → Fin 12 := ![![0,1,2,3,4,5,6,7,8,9,10,11],![1,0,4,5,2,3,7,6,9,8,11,10],![2,4,0,6,1,7,3,5,10,11,8,9],![3,6,7,8,5,10,11,9,0,2,4,1],![4,2,1,7,0,6,5,3,11,10,9,8],![5,7,6,9,3,11,10,8,1,4,2,0],![6,3,5,10,7,8,9,11,2,0,1,4],![7,5,3,11,6,9,8,10,4,1,0,2],![8,11,9,0,10,4,1,2,3,7,5,6],![9,10,8,1,11,2,0,4,5,6,3,7],![10,9,11,2,8,1,4,0,6,5,7,3],![11,8,10,4,9,0,2,1,7,3,6,5]]
def invTable : Fin 12 → Fin 12 := ![0,1,2,8,4,11,9,10,3,6,7,5]
instance : Group Element where
  mul x y := ⟨table x.index y.index⟩
  one := ⟨0⟩
  inv x := ⟨invTable x.index⟩
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul_cancel := by decide +kernel
def permutation (x : Element) : Equiv.Perm (Fin 4) :=
  let f : Fin 4 → Fin 4 := (![![0,1,2,3],![1,0,3,2],![2,3,0,1],![0,2,3,1],![3,2,1,0],![1,3,2,0],![2,0,1,3],![3,1,0,2],![0,3,1,2],![1,2,0,3],![2,1,3,0],![3,0,2,1]]) x.index
  let b : Fin 4 → Fin 4 := (![![0,1,2,3],![1,0,3,2],![2,3,0,1],![0,3,1,2],![3,2,1,0],![3,0,2,1],![1,2,0,3],![2,1,3,0],![0,2,3,1],![2,0,1,3],![3,1,0,2],![1,3,2,0]]) x.index
  ⟨f,b,by rcases x with ⟨x⟩; fin_cases x <;> decide +kernel,by rcases x with ⟨x⟩; fin_cases x <;> decide +kernel⟩
theorem permutation_mul : ∀ x y, permutation (x*y)=permutation x*permutation y := by decide +kernel
theorem permutation_even : ∀ x, permutation x ∈ alternatingGroup (Fin 4) := by
  have hh : ∀ x, Equiv.Perm.sign (permutation x)=1 := by decide +kernel
  intro x; exact (Equiv.Perm.mem_alternatingGroup).mpr (hh x)
def toA4 : Element →* alternatingGroup (Fin 4) where
  toFun x := ⟨permutation x,permutation_even x⟩
  map_one' := by decide +kernel
  map_mul' x y := Subtype.ext (permutation_mul x y)
theorem toA4_injective : Function.Injective toA4 := by
  have hh : ∀ x y : Element, permutation x=permutation y → x=y := by decide +kernel
  intro x y h; exact hh x y (congrArg Subtype.val h)
theorem card_A4 : Fintype.card (alternatingGroup (Fin 4))=12 := by decide +kernel
theorem toA4_bijective : Function.Bijective toA4 := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨toA4_injective,by rw [card_A4]; rfl⟩
noncomputable def a4Equiv : Element ≃* alternatingGroup (Fin 4) := MulEquiv.ofBijective toA4 toA4_bijective
def matrix : Fin 12 → Fin 4 → GQ := ![![⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],![⟨1,0⟩,⟨4,0⟩,⟨2,0⟩,⟨-1,0⟩],![⟨1,0⟩,⟨(-1/2),(3/2)⟩,⟨(-1/4),(-3/4)⟩,⟨-1,0⟩],![⟨1,0⟩,⟨-1,1⟩,⟨(-1/2),(1/2)⟩,⟨0,1⟩],![⟨1,0⟩,⟨(-1/2),(-3/2)⟩,⟨(-1/4),(3/4)⟩,⟨-1,0⟩],![⟨1,0⟩,⟨(11/5),(-3/5)⟩,⟨(-7/10),(-9/10)⟩,⟨(4/5),(3/5)⟩],![⟨1,0⟩,⟨(-7/5),(-9/5)⟩,⟨(11/10),(-3/10)⟩,⟨(4/5),(3/5)⟩],![⟨1,0⟩,⟨(5/17),(3/17)⟩,⟨(5/34),(3/34)⟩,⟨(-8/17),(-15/17)⟩],![⟨1,0⟩,⟨-1,-1⟩,⟨(-1/2),(-1/2)⟩,⟨0,-1⟩],![⟨1,0⟩,⟨(11/5),(3/5)⟩,⟨(-7/10),(9/10)⟩,⟨(4/5),(-3/5)⟩],![⟨1,0⟩,⟨(5/17),(-3/17)⟩,⟨(5/34),(-3/34)⟩,⟨(-8/17),(15/17)⟩],![⟨1,0⟩,⟨(-7/5),(9/5)⟩,⟨(11/10),(3/10)⟩,⟨(4/5),(-3/5)⟩]]
def multiply (m n : Fin 4 → GQ) : Fin 4 → GQ := ![m 0*n 0+m 1*n 2,m 0*n 1+m 1*n 3,m 2*n 0+m 3*n 2,m 2*n 1+m 3*n 3]
def determinant (m : Fin 4 → GQ) : GQ := m 0*m 3-m 1*m 2
theorem matrix_nondegenerate : ∀ j, determinant (matrix j) ≠ 0 := by decide +kernel
theorem matrix_projective_composition : ∀ j k, multiply (matrix j) (matrix k) = fun t => (multiply (matrix j) (matrix k) 0)*matrix (table j k) t := by decide +kernel
theorem matrix_distinct : Function.Injective matrix := by
  have hh : ∀ j k, matrix j=matrix k → j=k := by decide +kernel
  exact hh
theorem element_count : Fintype.card Element=12 := rfl
def cross2 (j k : Fin 12) : GQ := matrix j 0*matrix k 2-matrix k 0*matrix j 2
def cross1 (j k : Fin 12) : GQ := matrix j 0*matrix k 3+matrix j 1*matrix k 2-matrix k 0*matrix j 3-matrix k 1*matrix j 2
def cross0 (j k : Fin 12) : GQ := matrix j 1*matrix k 3-matrix k 1*matrix j 3
theorem cross_separation : ∀ j k, cross2 j k=0 → cross1 j k=0 → cross0 j k=0 → j=k := by decide +kernel
def elementOrder : Fin 12 → ℕ := ![1,2,2,3,2,3,3,3,3,3,3,3]
theorem exact_orders : ∀ g : Element, g^(elementOrder g.index)=1 ∧ ∀ m : Fin 3, 0<m.val → m.val<elementOrder g.index → g^m.val ≠ 1 := by decide +kernel
theorem order_distribution : ((List.finRange 12).filter (fun j => elementOrder j=1)).length=1 ∧ ((List.finRange 12).filter (fun j => elementOrder j=2)).length=3 ∧ ((List.finRange 12).filter (fun j => elementOrder j=3)).length=8 := by decide +kernel
def N : Polynomial GQ := poly [⟨-160,0⟩,⟨48,0⟩,⟨-240,0⟩,⟨-320,0⟩,⟨120,0⟩,⟨12,0⟩,⟨20,0⟩]
def D : Polynomial GQ := poly [⟨-1088,0⟩,⟨2816,0⟩,⟨5632,0⟩,⟨7040,0⟩,⟨-8976,0⟩,⟨4224,0⟩,⟨0,0⟩,⟨2112,0⟩,⟨2244,0⟩,⟨880,0⟩,⟨-352,0⟩,⟨88,0⟩,⟨17,0⟩]
def V : Polynomial GQ := poly [⟨-192,0⟩,⟨416,0⟩,⟨-56,0⟩,⟨-116,0⟩,⟨-272,0⟩,⟨26,0⟩,⟨200,0⟩,⟨140,0⟩,⟨64,0⟩,⟨7,0⟩]
def Ncoeff : List GQ := [⟨-160,0⟩,⟨48,0⟩,⟨-240,0⟩,⟨-320,0⟩,⟨120,0⟩,⟨12,0⟩,⟨20,0⟩]
def Dcoeff : List GQ := [⟨-1088,0⟩,⟨2816,0⟩,⟨5632,0⟩,⟨7040,0⟩,⟨-8976,0⟩,⟨4224,0⟩,⟨0,0⟩,⟨2112,0⟩,⟨2244,0⟩,⟨880,0⟩,⟨-352,0⟩,⟨88,0⟩,⟨17,0⟩]
def Vcoeff : List GQ := [⟨-192,0⟩,⟨416,0⟩,⟨-56,0⟩,⟨-116,0⟩,⟨-272,0⟩,⟨26,0⟩,⟨200,0⟩,⟨140,0⟩,⟨64,0⟩,⟨7,0⟩]
def Zncoeff : List GQ := [⟨-64,0⟩,⟨-64,0⟩,⟨48,0⟩,⟨32,0⟩,⟨-16,0⟩]
def Zdcoeff : List GQ := [⟨-4,0⟩,⟨16,0⟩,⟨0,0⟩,⟨8,0⟩,⟨1,0⟩]
end ArithCoh.Parshin.IntrinsicDescent.Deck
