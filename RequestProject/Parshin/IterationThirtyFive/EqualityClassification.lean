import RequestProject.Parshin.IterationThirtyFive.SquareRigidity
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyFive
open Polynomial
open ArithCoh.Parshin.IterationThirtyThree

/-- Equal-degree divisibility forces a constant quotient; its opposite
factor relation then determines the original parameters. No root signs or
normal form are presupposed. -/
theorem ordered_factor_normalform {n b c d : ℚ[X]}
    (hc : 0<c.natDegree) (hd : d.natDegree=2*c.natDegree)
    (hprod : c*d=4*(n-1))
    (hdiv : c^2-4=d*((b+1)*c-d)) : n=parameterN (b+1) := by
  have hdeg : (c^2-4).natDegree=2*c.natDegree := by
    rw [show (4:ℚ[X])=C (4:ℚ) by simp [C_ofNat],natDegree_sub_C,natDegree_pow]
  have hc0 : c≠0 := by intro he;simp [he] at hc
  have hd0 : d≠0 := by intro he;simp [he] at hd;omega
  have hr0 : (b+1)*c-d≠0 := by
    intro he;rw [he,mul_zero] at hdiv
    rw [hdiv,natDegree_zero] at hdeg;omega
  have hrd : ((b+1)*c-d).natDegree=0 := by
    have h := congrArg natDegree hdiv
    rw [natDegree_mul hd0 hr0,hdeg,hd] at h
    omega
  let k : ℚ := ((b+1)*c-d).coeff 0
  have hr : (b+1)*c-d=C k := eq_C_of_natDegree_eq_zero hrd
  have hconst : (C k)^2-4=c*((b+1)*C k-c) := by
    rw [hr] at hdiv
    linear_combination hdiv-(C k)*hr
  have hconstdeg : ((C k)^2-4).natDegree=0 := by
    have he : (C k)^2-4=C (k^2-4) := by rw [map_sub,map_pow,C_ofNat]
    rw [he,natDegree_C]
  have hk : (C k)^2-4=0 :=
    eq_zero_of_dvd_of_natDegree_lt ⟨_,hconst⟩ (by rw [hconstdeg];exact hc)
  have hc' : c=(b+1)*C k := by
    have he : c*((b+1)*C k-c)=0 := by rw [←hconst,hk]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc0)).symm
  have hd' : d=C k*((b+1)^2-1) := by
    rw [hc'] at hr
    linear_combination -hr
  rw [hc',hd'] at hprod
  have he : 4*(n-parameterN (b+1))=0 := by
    unfold parameterN
    linear_combination -hprod+((b+1)*((b+1)^2-1))*hk
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))

/-- Full equality classification: every optimum is a polynomial pullback
of the cubic–linear family, with the same degree as b. -/
theorem two_square_equality_classification {n b U V : ℚ[X]}
    (hn : 0<n.natDegree) (hb : 0<b.natDegree)
    (hp : U^2=factorP n b) (hm : V^2=factorM n b)
    (ha : factorA n b≠0) (he : n.natDegree=3*b.natDegree) :
    ∃ u : ℚ[X], u.natDegree=b.natDegree ∧
      n=parameterN u ∧ b=parameterB u := by
  have hdata := two_square_degree_data hn hb hp hm
  have hid := square_factor_identities hp hm
  have hn1 : n-1≠0 := by
    intro hz
    have hdeg := congrArg natDegree hz
    rw [show (1:ℚ[X])=C (1:ℚ) by simp,natDegree_sub_C,natDegree_zero] at hdeg
    omega
  have hbounds := factor_degree_bounds hn1 (by simpa [factorA] using ha)
    hid.1 hid.2.1 hid.2.2
  have hnform : n=parameterN (b+1) := by
    rcases le_total (V-U).natDegree (V+U).natDegree with h | h
    · have hu := hdata.2.2
      rw [max_eq_right h] at hu
      apply ordered_factor_normalform (c:=V-U) (d:=V+U) _ _ hid.1 hid.2.1
      · omega
      · omega
    · have hu := hdata.2.2
      rw [max_eq_left h] at hu
      apply ordered_factor_normalform (c:=V+U) (d:=V-U) _ _
        (by simpa [mul_comm] using hid.1) hid.2.2
      · omega
      · omega
  refine ⟨b+1,?_,hnform,?_⟩
  · simpa using (natDegree_add_C (p:=b) (a:=(1:ℚ)))
  · unfold parameterB;ring
end ArithCoh.Parshin.IterationThirtyFive
