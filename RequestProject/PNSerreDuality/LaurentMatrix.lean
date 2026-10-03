module
public import RequestProject.PNSerreDuality.MonomialDuality
public import RequestProject.PNSerreDuality.LaurentProductLemmas
/-! The Laurent multiplication matrix is literally the identity in the complementary bases. -/
@[expose] public section
noncomputable section
open Finset ArithCoh.PNCoh ArithCoh.Laurent
namespace ArithCoh.PNSerre
local instance (N k : ℕ) : DecidableEq (H0Idx N k) := Classical.decEq _
variable (R : Type) [CommRing R]
/-- Extracting the residue coefficient after monomial multiplication gives Kronecker delta. -/
theorem laurent_monomial_matrix (N k : ℕ) (b c : H0Idx N k) :
    ((laurentProduct R N (AddMonoidAlgebra.single (fun i => (b.val i : ℤ)) (1 : R))
      (AddMonoidAlgebra.single (fun i => -((c.val i : ℤ) + 1)) 1))
      (fun _ => (-1 : ℤ))) = if b = c then 1 else 0 := by
  classical
  rw [laurentProduct_single, one_mul]
  have h : (fun i => (b.val i : ℤ)) + (fun i => -((c.val i : ℤ) + 1)) =
      (fun _ => (-1 : ℤ)) ↔ b = c := by
    constructor
    · intro he
      apply Subtype.ext
      funext i
      have hi := congrFun he i
      change (b.val i : ℤ) + -((c.val i : ℤ) + 1) = -1 at hi
      omega
    · rintro rfl
      funext i
      simp
  simp only [Finsupp.single_apply, h]
end ArithCoh.PNSerre
