module
public import RequestProject.PNSerreDuality.LaurentAlgebra
/-! Explicit convolution on individual Laurent monomials. -/
@[expose] public section
noncomputable section
open ArithCoh.Laurent ArithCoh.PNCoh
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R] (N : ℕ)
@[simp] theorem laurentProduct_single (u v : Fin (N+1) → ℤ) (r s : R) :
    laurentProduct R N (Finsupp.single u r) (Finsupp.single v s) =
      Finsupp.single (u+v) (r*s) :=
  AddMonoidAlgebra.single_mul_single u v r s
end ArithCoh.PNSerre
