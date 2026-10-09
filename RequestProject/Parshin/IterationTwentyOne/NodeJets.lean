import RequestProject.Parshin.IterationTwentyOne.CianiAlgebra

/-! Genuine polynomial partials and seven representative transverse node jets.
Nonzero Hessian supplies the algebraic node test. No completed stable scheme
or equality of node thickness and arithmetic boundary is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyOne
variable {R : Type*} [CommRing R]

@[simp] theorem pderiv_two (j : Fin 3) :
    MvPolynomial.pderiv j (2:MvPolynomial (Fin 3) R)=0 := by
  simpa only [map_ofNat] using (MvPolynomial.pderiv_C (i:=j) (a:=(2:R)))
@[simp] theorem pderiv_four (j : Fin 3) :
    MvPolynomial.pderiv j (4:MvPolynomial (Fin 3) R)=0 := by
  simpa only [map_ofNat] using (MvPolynomial.pderiv_C (i:=j) (a:=(4:R)))
@[simp] theorem pderiv_six (j : Fin 3) :
    MvPolynomial.pderiv j (6:MvPolynomial (Fin 3) R)=0 := by
  simpa only [map_ofNat] using (MvPolynomial.pderiv_C (i:=j) (a:=(6:R)))

def cianiDu (n u v w : R) : R := 4*(n-2)*u^3+4*(-n-6)*u*v^2-4*n*u*w^2
def cianiDv (n u v w : R) : R := 4*(n-2)*v^3+4*(-n-6)*u^2*v+4*n*v*w^2
def cianiDw (n u v w : R) : R := 4*(n-1)*w^3-4*n*u^2*w+4*n*v^2*w

def cianiHuu (n u v w : R) : R := 12*(n-2)*u^2+4*(-n-6)*v^2-4*n*w^2
def cianiHvv (n u v w : R) : R := 12*(n-2)*v^2+4*(-n-6)*u^2+4*n*w^2
def cianiHww (n u v w : R) : R := 12*(n-1)*w^2-4*n*u^2+4*n*v^2
def cianiHuv (n u v : R) : R := 8*(-n-6)*u*v
def cianiHuw (n u w : R) : R := -8*n*u*w
def cianiHvw (n v w : R) : R := 8*n*v*w

def cianiHessianUV (n u v w : R) : R := cianiHuu n u v w*cianiHvv n u v w-(cianiHuv n u v)^2
def cianiHessianUW (n u v w : R) : R := cianiHuu n u v w*cianiHww n u v w-(cianiHuw n u w)^2
def cianiHessianVW (n u v w : R) : R := cianiHvv n u v w*cianiHww n u v w-(cianiHvw n v w)^2

def actualCiani (n : R) : MvPolynomial (Fin 3) R :=
  ciani (MvPolynomial.C n) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

theorem actual_ciani_partials (n u v w : R) :
    MvPolynomial.eval ![u,v,w] (actualCiani n)=ciani n u v w ∧
    MvPolynomial.eval ![u,v,w] (MvPolynomial.pderiv 0 (actualCiani n))=cianiDu n u v w ∧
    MvPolynomial.eval ![u,v,w] (MvPolynomial.pderiv 1 (actualCiani n))=cianiDv n u v w ∧
    MvPolynomial.eval ![u,v,w] (MvPolynomial.pderiv 2 (actualCiani n))=cianiDw n u v w := by
  simp [actualCiani,ciani,cianiDu,cianiDv,cianiDw]
  repeat' constructor
  all_goals ring

theorem actual_ciani_hessian (n u v w : R) :
    MvPolynomial.eval ![u,v,w] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (actualCiani n)))=cianiHuu n u v w ∧
    MvPolynomial.eval ![u,v,w] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (actualCiani n)))=cianiHvv n u v w ∧
    MvPolynomial.eval ![u,v,w] (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 (actualCiani n)))=cianiHww n u v w ∧
    MvPolynomial.eval ![u,v,w] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (actualCiani n)))=cianiHuv n u v ∧
    MvPolynomial.eval ![u,v,w] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 (actualCiani n)))=cianiHuw n u w ∧
    MvPolynomial.eval ![u,v,w] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 (actualCiani n)))=cianiHvw n v w := by
  simp [actualCiani,ciani,cianiHuu,cianiHvv,cianiHww,cianiHuv,cianiHuw,cianiHvw]
  repeat' constructor
  all_goals ring

theorem axial_node_jets :
    ciani (1:R) 0 0 1=0 ∧ cianiDu (1:R) 0 0 1=0 ∧ cianiDv (1:R) 0 0 1=0 ∧
    cianiHessianUV (1:R) 0 0 1= -16 ∧
    ciani (2:R) 1 0 0=0 ∧ cianiDv (2:R) 1 0 0=0 ∧ cianiDw (2:R) 1 0 0=0 ∧
    cianiHessianVW (2:R) 1 0 0=256 ∧
    ciani (2:R) 0 1 0=0 ∧ cianiDu (2:R) 0 1 0=0 ∧ cianiDw (2:R) 0 1 0=0 ∧
    cianiHessianUW (2:R) 0 1 0= -256 := by
  norm_num [ciani,cianiDu,cianiDv,cianiDw,cianiHessianUV,cianiHessianUW,cianiHessianVW,
    cianiHuu,cianiHvv,cianiHww,cianiHuv,cianiHuw,cianiHvw]

/-- Covers both square roots of -1 in every extension field. -/
theorem imaginary_node_jets {i : R} (hi : i^2= -1) :
    ciani (2:R) 1 i 2=0 ∧ cianiDv (2:R) 1 i 2=0 ∧ cianiDw (2:R) 1 i 2=0 ∧
    cianiHessianVW (2:R) 1 i 2=1024 ∧
    ciani (-2:R) 1 i 0=0 ∧ cianiDv (-2:R) 1 i 0=0 ∧ cianiDw (-2:R) 1 i 0=0 ∧
    cianiHessianVW (-2:R) 1 i 0=512 ∧ (1-i^2-2^2)^2=4 ∧ (1-i^2)^2=4 := by
  have hi3 : i^3= -i := by
    calc
      i^3=i*i^2 := by ring
      _= -i := by rw [hi];ring
  have hi4 : i^4=1 := by
    calc
      i^4=(i^2)^2 := by ring
      _=1 := by rw [hi];ring
  simp only [ciani,cianiDv,cianiDw,cianiHessianVW,cianiHvv,cianiHww,cianiHvw]
  repeat' constructor
  all_goals ring_nf
  all_goals simp [hi,hi3,hi4]
  all_goals ring

/-- The cases n=2/3, formulated without dividing by 3 in a general ring. -/
theorem conic_node_jets {n r i : R} (hn : 3*n=2) (hr : r^2=2) (hi : i^2= -1) :
    ciani n 0 1 r=0 ∧ cianiDu n 0 1 r=0 ∧ cianiDw n 0 1 r=0 ∧
    3*cianiHessianUW n 0 1 r=512 ∧
    ciani n 1 0 (i*r)=0 ∧ cianiDv n 1 0 (i*r)=0 ∧ cianiDw n 1 0 (i*r)=0 ∧
    3*cianiHessianVW n 1 0 (i*r)= -512 ∧
    (0-1-r^2)^2=9 ∧ (1-(i*r)^2)^2=9 := by
  simp only [ciani,cianiDu,cianiDv,cianiDw,cianiHessianUW,cianiHessianVW,
    cianiHuu,cianiHvv,cianiHww,cianiHuw,cianiHvw]
  have hr3 : r^3=2*r := by
    calc
      r^3=r*r^2 := by ring
      _=2*r := by rw [hr];ring
  have hr4 : r^4=4 := by
    calc
      r^4=(r^2)^2 := by ring
      _=4 := by rw [hr];ring
  have hi3 : i^3= -i := by
    calc
      i^3=i*i^2 := by ring
      _= -i := by rw [hi];ring
  have hi4 : i^4=1 := by
    calc
      i^4=(i^2)^2 := by ring
      _=1 := by rw [hi];ring
  repeat' constructor
  all_goals ring_nf
  all_goals simp only [hr,hr3,hr4,hi,hi3,hi4]
  all_goals ring_nf
  all_goals
    solve
    | ring
    | linear_combination (norm := ring_nf) 3*hn
    | linear_combination (norm := ring_nf) 4*r*hn
    | linear_combination (norm := ring_nf) -4*i*r*hn
    | linear_combination (norm := ring_nf) (-336*n-608)*hn
    | linear_combination (norm := ring_nf) (336*n+608)*hn

/-- The seven Hessians are genuinely nonzero over all fields where 2 is
nonzero, with both choices of the supplied square roots covered. -/
theorem all_node_hessians_nonzero {K : Type*} [Field K] (h2 : (2:K)≠0)
    {n r i : K} (hn : 3*n=2) (hr : r^2=2) (hi : i^2= -1) :
    cianiHessianUV (1:K) 0 0 1≠0 ∧
    cianiHessianVW (2:K) 1 0 0≠0 ∧
    cianiHessianUW (2:K) 0 1 0≠0 ∧
    cianiHessianVW (2:K) 1 i 2≠0 ∧
    cianiHessianVW (-2:K) 1 i 0≠0 ∧
    cianiHessianUW n 0 1 r≠0 ∧ cianiHessianVW n 1 0 (i*r)≠0 := by
  have h16 : (16:K)≠0 := by convert pow_ne_zero 4 h2 using 1 <;> norm_num
  have h256 : (256:K)≠0 := by convert pow_ne_zero 8 h2 using 1 <;> norm_num
  have h512 : (512:K)≠0 := by convert pow_ne_zero 9 h2 using 1 <;> norm_num
  have h1024 : (1024:K)≠0 := by convert pow_ne_zero 10 h2 using 1 <;> norm_num
  rcases axial_node_jets (R:=K) with ⟨_,_,_,ha,_,_,_,hb,_,_,_,hc⟩
  rcases imaginary_node_jets hi with ⟨_,_,_,hd,_,_,_,he,_,_⟩
  rcases conic_node_jets hn hr hi with ⟨_,_,_,hf,_,_,_,hg,_,_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ha];exact neg_ne_zero.mpr h16
  · rw [hb];exact h256
  · rw [hc];exact neg_ne_zero.mpr h256
  · rw [hd];exact h1024
  · rw [he];exact h512
  · intro hz
    rw [hz,mul_zero] at hf
    exact h512 hf.symm
  · intro hz
    rw [hz,mul_zero] at hg
    exact (neg_ne_zero.mpr h512) hg.symm

end ArithCoh.Parshin.IterationTwentyOne
