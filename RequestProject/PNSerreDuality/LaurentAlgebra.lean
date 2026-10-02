module
public import RequestProject.PNCohomology.LaurentEmbed
/-! Explicit Laurent convolution, distinguished from pointwise multiplication of Finsupp. -/
@[expose] public section
noncomputable section
open ArithCoh.Laurent ArithCoh.PNCoh
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R] (N : ℕ)
/-- Laurent multiplication is group-algebra convolution, not pointwise coefficient multiplication. -/
def laurentProduct (p q : L (Fin (N+1)) R) : L (Fin (N+1)) R :=
  @Mul.mul (LR R N) AddMonoidAlgebra.instMul p q
end ArithCoh.PNSerre
