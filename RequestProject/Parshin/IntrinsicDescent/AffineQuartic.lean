import RequestProject.Parshin.IntrinsicDescent.CertificateAlgebra
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.AffineQuartic
open Polynomial

/-- The actual H4/G smoothness criterion in an affine chart, over any field
of characteristic different from two. Applying the same argument in the
reversed chart covers the binary infinity roots in the finite certificates. -/
theorem no_singular_point {K : Type*} [Field K] (a : K) (H J : Polynomial K)
    (h2 : (2:K) ≠ 0) (ha : a ≠ 0)
    (hJ : IsCoprime J J.derivative)
    (hG : IsCoprime (H^2-C (4*a)*J) (H^2-C (4*a)*J).derivative)
    (x y : K) :
    ¬(a*x^4+H.eval y*x^2+J.eval y=0 ∧
      4*a*x^3+2*H.eval y*x=0 ∧ H.derivative.eval y*x^2+J.derivative.eval y=0) := by
  rintro ⟨hf,hx,hy⟩
  rcases hJ with ⟨U,V,hbez⟩
  by_cases hz : x=0
  · have h0 : J.eval y=0 := by simpa [hz] using hf
    have h1 : J.derivative.eval y=0 := by simpa [hz] using hy
    exact Certificate.bezout_no_common_root (RingHom.id K) J J.derivative U V hbez y ⟨h0,h1⟩
  · have hmul : (2*x)*(2*a*x^2+H.eval y)=0 := by linear_combination hx
    have hrel : 2*a*x^2+H.eval y=0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 hz)
    have hg0 : H.eval y^2-4*a*J.eval y=0 := by
      linear_combination -4*a*hf+(H.eval y+2*a*x^2)*hrel
    have hg1 : 2*H.eval y*H.derivative.eval y-4*a*J.derivative.eval y=0 := by
      linear_combination 2*H.derivative.eval y*hrel-4*a*hy
    rcases hG with ⟨U',V',hgbez⟩
    apply Certificate.bezout_no_common_root (RingHom.id K) _ _ U' V' hgbez y
    constructor
    · simpa using hg0
    · simpa [derivative_pow,eval_mul,eval_sub,derivative_mul] using hg1
end ArithCoh.Parshin.IntrinsicDescent.AffineQuartic
