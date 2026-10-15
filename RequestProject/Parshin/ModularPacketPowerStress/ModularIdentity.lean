import RequestProject.Parshin.IntrinsicDescent.CertificateAlgebra
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.ModularPacketPowerStress.Modular
open ArithCoh.Parshin.IntrinsicDescent.Certificate
abbrev R := QuadraticAlgebra ℚ 3 0
def sqrtThree : R := ⟨0,1⟩
def b : R := 3*sqrtThree-5
def a : R := 12*sqrtThree
theorem sqrtThree_square : sqrtThree^2=3 := by decide +kernel
theorem mobius_determinant_nonzero : b*b+2 ≠ 0 := by decide +kernel
def Nc : List R := [⟨-160,0⟩,⟨48,0⟩,⟨-240,0⟩,⟨-320,0⟩,⟨120,0⟩,⟨12,0⟩,⟨20,0⟩]
def N : Polynomial R := poly Nc
def Dc : List R := [⟨-1088,0⟩,⟨2816,0⟩,⟨5632,0⟩,⟨7040,0⟩,⟨-8976,0⟩,⟨4224,0⟩,⟨0,0⟩,⟨2112,0⟩,⟨2244,0⟩,⟨880,0⟩,⟨-352,0⟩,⟨88,0⟩,⟨17,0⟩]
def D : Polynomial R := poly Dc
def Uc : List R := [⟨-2,0⟩,⟨-5,3⟩]
def U : Polynomial R := poly Uc
def Vc : List R := [⟨-5,3⟩,⟨1,0⟩]
def V : Polynomial R := poly Vc
def Ac : List R := [⟨0,72⟩,⟨0,0⟩,⟨-6,0⟩]
def A : Polynomial R := poly Ac
def Bc : List R := [⟨0,0⟩,⟨0,96⟩,⟨0,0⟩,⟨-8,0⟩]
def B : Polynomial R := poly Bc
def jNc : List R := scaleList 27 (mulList (powList Uc 3) (powList (addList (powList Uc 3) (scaleList 8 (powList Vc 3))) 3))
def jDc : List R := mulList (powList Vc 3) (powList (addList (powList Uc 3) (scaleList (-1) (powList Vc 3))) 3)
def jN : Polynomial R := poly jNc
def jD : Polynomial R := poly jDc
theorem jN_formula : jN=27*U^3*(U^3+8*V^3)^3 := by
  simp [jN,jNc,U,V,poly_scale,poly_mul,poly_pow,poly_add,Polynomial.C_ofNat,mul_assoc]
theorem jD_formula : jD=V^3*(U^3-V^3)^3 := by
  simp [jD,jDc,U,V,poly_scale,poly_mul,poly_pow,poly_add,sub_eq_add_neg]
theorem exact_modular_pullback :
    jN*(Polynomial.C a*D+N^2)=1728*(Polynomial.C a*D-N^2)*jD := by
  have h := polynomial_eq
    (mulList jNc (addList (scaleList a Dc) (powList Nc 2)))
    (scaleList 1728 (mulList (addList (scaleList a Dc) (scaleList (-1) (powList Nc 2))) jDc))
    (by decide +kernel)
  convert h using 1 <;> simp [jN,jD,N,D,poly_mul,poly_add,poly_scale,poly_pow,sub_eq_add_neg,Polynomial.C_ofNat] <;> ring
def bezoutU : Polynomial R := poly [⟨(-2946469/544195584),0⟩,⟨(-235883/90699264),0⟩,⟨(403655/1088391168),0⟩,⟨(457249/241864704),0⟩,⟨(-154255/136048896),0⟩,⟨(-432293/544195584),0⟩,⟨(-287321/181398528),0⟩,⟨(-518687/544195584),0⟩,⟨(-1428115/8707129344),0⟩,⟨(345475/4353564672),0⟩,⟨(-583895/17414258688),0⟩,⟨(-186745/34828517376),0⟩]
def bezoutW : Polynomial R := poly [⟨(-133751/1088391168),0⟩,⟨(-379795/2176782336),0⟩,⟨(-68185/1088391168),0⟩,⟨(47905/1088391168),0⟩,⟨(92105/8707129344),0⟩,⟨(54925/8707129344),0⟩]
theorem parameter_coprime : IsCoprime N D := by
  refine ⟨bezoutU,bezoutW,?_⟩
  unfold bezoutU bezoutW N D
  apply polynomial_bezout
  decide +kernel
theorem parameter_degrees : N.natDegree=6 ∧ D.natDegree=12 := by
  constructor <;> simp only [N,D,Nc,Dc,poly,mul_zero,add_zero] <;> compute_degree! <;> decide +kernel
def discC : List R := scaleList (-16) (addList (scaleList 4 (powList Ac 3)) (scaleList 27 (powList Bc 2)))
def disc : Polynomial R := poly discC
theorem discriminant_formula : disc= -16*(4*A^3+27*B^2) := by
  simp [disc,discC,A,B,poly_scale,poly_add,poly_pow,Polynomial.C_ofNat,neg_mul]
  ring
def expectedDisc : Polynomial R := poly [⟨0,-71663616⟩,⟨0,0⟩,⟨5971968,0⟩,⟨0,0⟩,⟨0,165888⟩,⟨0,0⟩,⟨-13824,0⟩]
theorem auxiliary_discriminant : disc=expectedDisc := by
  unfold disc expectedDisc
  apply polynomial_eq
  decide +kernel
theorem auxiliary_j : (-48*A)^3*(poly [a,0,1])=1728*(poly [a,0,-1])*disc := by
  have h := polynomial_eq
    (mulList (powList (scaleList (-48) Ac) 3) [a,0,1])
    (scaleList 1728 (mulList [a,0,-1] discC)) (by decide +kernel)
  convert h using 1 <;> simp [A,disc,poly_mul,poly_pow,poly_scale,Polynomial.C_ofNat] <;> ring
def HAc : List R := [⟨0,0⟩,⟨-216,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-27,0⟩]
def HBc : List R := [⟨-432,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-1080,0⟩,⟨0,0⟩,⟨0,0⟩,⟨54,0⟩]
def HDc : List R := scaleList (-16) (addList (scaleList 4 (powList HAc 3)) (scaleList 27 (powList HBc 2)))
theorem hesse_j :
    (-48*poly HAc)^3*(poly [-1,0,0,1])^3=
      27*(poly [0,1])^3*(poly [8,0,0,1])^3*poly HDc := by
  have h := polynomial_eq
    (mulList (powList (scaleList (-48) HAc) 3) (powList [-1,0,0,1] 3))
    (scaleList 27 (mulList (mulList (powList [0,1] 3) (powList [8,0,0,1] 3)) HDc))
    (by decide +kernel)
  simpa [poly_mul,poly_pow,poly_scale,Polynomial.C_ofNat,mul_assoc,neg_mul] using h
abbrev C := QuadraticAlgebra R (-1) 0
def zeta : C := ⟨⟨-1/2,0⟩,⟨0,1/2⟩⟩
def flex (pos j : Fin 3) : Fin 3 → C :=
  if pos=0 then ![0,1,-zeta^j.val]
  else if pos=1 then ![1,0,-zeta^j.val] else ![1,-zeta^j.val,0]
theorem zeta_cube : zeta^3=1 ∧ zeta ≠ 1 := by decide +kernel
theorem flex_identities : ∀ pos j,
    let v := flex pos j
    v 0^3+v 1^3+v 2^3=0 ∧ v 0*v 1*v 2=0 := by decide +kernel
theorem on_hesse_and_hessian (t : C) (pos j : Fin 3) :
    let v := flex pos j
    v 0^3+v 1^3+v 2^3-3*t*v 0*v 1*v 2=0 ∧
    (216-54*t^3)*v 0*v 1*v 2-54*t^2*(v 0^3+v 1^3+v 2^3)=0 := by
  have hh := flex_identities pos j
  dsimp only at hh ⊢
  constructor
  · linear_combination hh.1-3*t*hh.2
  · linear_combination (216-54*t^3)*hh.2-54*t^2*hh.1
theorem flexes_distinct : Function.Injective (fun p : Fin 3 × Fin 3 => flex p.1 p.2) := by
  have hh : ∀ p q : Fin 3 × Fin 3, flex p.1 p.2=flex q.1 q.2 → p=q := by decide +kernel
  exact hh
theorem genus_five_RH (g : ℤ) (h : 2*g-2= -2*12+4*(12-4)) : g=5 := by omega
end ArithCoh.Parshin.ModularPacketPowerStress.Modular
