import RequestProject.Parshin.PicardToricIntegration.ToricPresentation

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardToricIntegration
open PicardXLB2
variable {B : Type*} [CommRing B]

lemma unscaled_coordinate_equations {A : Type*} [CommRing A]
    (g : Aˣ) (a b z q y s : A)
    (ha : a^3=z*(g:A)^6) (hb : q=(g:A)^6*b^3)
    (hy : y*(g:A)^3=a^2) (hs : a*b=s) :
    ((↑(g⁻¹):A)^2*a)^3=z ∧ ((g:A)^2*b)^3=q ∧
    (g:A)*((↑(g⁻¹):A)^2*a)^2=y ∧
    ((↑(g⁻¹):A)^2*a)*((g:A)^2*b)=s := by
  have hg : (↑(g⁻¹):A)*(g:A)=1 := g.inv_val
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_pow,ha]
    calc
      _=z*((↑(g⁻¹):A)*(g:A))^6 := by ring
      _=z := by rw [hg];ring
  · rw [mul_pow]; linear_combination -hb
  · rw [mul_pow,←hy]
    calc
      _=y*((↑(g⁻¹):A)*(g:A))^4 := by ring
      _=y := by rw [hg];ring
  · calc
      _=(a*b)*((↑(g⁻¹):A)*(g:A))^2 := by ring
      _=s := by rw [hg,hs];ring

abbrev OldAlgebra (z q y s : B) (g : Bˣ) := NormalizationAlgebra z q y s (g^3)

/-- Sends the old coordinates to gamma² U and gamma⁻² V. -/
def oldToToric (z q y s : B) (g : Bˣ) : OldAlgebra z q y s g →+* ToricAlgebra z q y s g := by
  let f := algebraMap B (ToricAlgebra z q y s g)
  let gu := Units.map f.toMonoidHom g
  let u := toricCoordinate z q y s g 0
  let v := toricCoordinate z q y s g 1
  have ht := toric_equations z q y s g
  have ho := old_coordinate_equations gu u v (f z) (f q) (f y) (f s) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  refine normalizationLift f z q y s (g^3) ((gu:_ )^2*u) ((↑(gu⁻¹):_)^2*v) ?_ ?_ ?_ ho.2.2.2
  · simpa only [map_mul,map_pow,Units.val_pow_eq_pow_val,Units.coe_map] using ho.1
  · have hg : (↑(gu⁻¹):ToricAlgebra z q y s g)*(gu:_)=1 := gu.inv_val
    have hv : ((↑(gu⁻¹):ToricAlgebra z q y s g)^2*v)^3=f q*(↑(gu⁻¹):_)^6 := by
      rw [ho.2.1]
      calc
        _=((↑(gu⁻¹):_)^2*v)^3*((↑(gu⁻¹):_)*(gu:_))^6 := by rw [hg];ring
        _=_ := by ring
    simpa [gu,map_mul,map_pow,inv_pow,←pow_mul,Nat.reduceMul] using hv
  · simpa only [map_mul,map_pow,Units.val_pow_eq_pow_val,Units.coe_map] using ho.2.2.1.symm

/-- Sends U,V to gamma⁻² u_old and gamma² v_old. -/
def toricToOld (z q y s : B) (g : Bˣ) : ToricAlgebra z q y s g →+* OldAlgebra z q y s g := by
  let f := algebraMap B (OldAlgebra z q y s g)
  let gu := Units.map f.toMonoidHom g
  let a := normalizationCoordinate z q y s (g^3) 0
  let b := normalizationCoordinate z q y s (g^3) 1
  have he := normalization_equations z q y s (g^3)
  have ha : a^3=f z*(gu:_)^6 := by
    simpa only [a,f,gu,map_pow,Units.val_pow_eq_pow_val,Units.coe_map,←pow_mul,Nat.reduceMul] using he.1.symm
  have hb : f q=(gu:_)^6*b^3 := by
    simpa only [b,f,gu,map_pow,Units.val_pow_eq_pow_val,Units.coe_map,←pow_mul,Nat.reduceMul] using he.2.1
  have hy : f y*(gu:_)^3=a^2 := by
    simpa only [a,f,gu,map_pow,Units.val_pow_eq_pow_val,Units.coe_map,←pow_mul,Nat.reduceMul] using he.2.2.1
  have hs : a*b=f s := he.2.2.2
  have hu := unscaled_coordinate_equations gu a b (f z) (f q) (f y) (f s) ha hb hy hs
  exact toricLift f z q y s g ((↑(gu⁻¹):_)^2*a) ((gu:_)^2*b) hu.1 hu.2.1 hu.2.2.1 hu.2.2.2

lemma oldToToric_base (z q y s b : B) (g : Bˣ) :
    oldToToric z q y s g (algebraMap B _ b)=algebraMap B _ b := by
  unfold oldToToric
  exact normalizationLift_base _ _ _ _ _ _ _ _ _ _ _ _ b
lemma toricToOld_base (z q y s b : B) (g : Bˣ) :
    toricToOld z q y s g (algebraMap B _ b)=algebraMap B _ b := by
  unfold toricToOld
  exact toricLift_base _ _ _ _ _ _ _ _ _ _ _ _ b

lemma oldToToric_coordinate (z q y s : B) (g : Bˣ) (i : Fin 2) :
    oldToToric z q y s g (normalizationCoordinate z q y s (g^3) i)=
      ![(algebraMap B _ (g:B))^2*toricCoordinate z q y s g 0,
        (algebraMap B _ (↑(g⁻¹):B))^2*toricCoordinate z q y s g 1] i := by
  unfold oldToToric
  simpa using normalizationLift_coordinate _ _ _ _ _ _ _ _ _ _ _ _ i
lemma toricToOld_coordinate (z q y s : B) (g : Bˣ) (i : Fin 2) :
    toricToOld z q y s g (toricCoordinate z q y s g i)=
      ![(algebraMap B _ (↑(g⁻¹):B))^2*normalizationCoordinate z q y s (g^3) 0,
        (algebraMap B _ (g:B))^2*normalizationCoordinate z q y s (g^3) 1] i := by
  unfold toricToOld
  simpa using toricLift_coordinate _ _ _ _ _ _ _ _ _ _ _ _ i

lemma quotient_hom_ext {A : Type*} [CommRing A] (I : Ideal (MvPolynomial (Fin 2) B))
    (f h : (MvPolynomial (Fin 2) B ⧸ I) →+* A)
    (hb : ∀ b, f (algebraMap B _ b)=h (algebraMap B _ b))
    (hx : ∀ i, f (Ideal.Quotient.mk I (MvPolynomial.X i))=
      h (Ideal.Quotient.mk I (MvPolynomial.X i))) : f=h := by
  apply RingHom.ext
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C b => exact hb b
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,hx i]

lemma scale_cancel {A : Type*} [CommRing A] (a b x : A) (h : a*b=1) :
    a^2*(b^2*x)=x := by
  calc
    _=(a*b)^2*x := by ring
    _=x := by rw [h];ring

lemma old_toric_inverse (z q y s : B) (g : Bˣ) :
    (toricToOld z q y s g).comp (oldToToric z q y s g)=RingHom.id _ := by
  apply quotient_hom_ext
  · intro b; simp only [RingHom.comp_apply,oldToToric_base,toricToOld_base,RingHom.id_apply]
  · intro i
    have hi : algebraMap B (OldAlgebra z q y s g) (g:B)*algebraMap B _ (↑(g⁻¹):B)=1 := by
      rw [←map_mul];simp
    fin_cases i
    · change toricToOld z q y s g (oldToToric z q y s g (normalizationCoordinate z q y s (g^3) 0))=_
      rw [oldToToric_coordinate]
      change toricToOld z q y s g ((algebraMap B _ (g:B))^2*toricCoordinate z q y s g 0)=_
      rw [map_mul,map_pow,toricToOld_base,toricToOld_coordinate]
      exact scale_cancel _ _ _ hi
    · change toricToOld z q y s g (oldToToric z q y s g (normalizationCoordinate z q y s (g^3) 1))=_
      rw [oldToToric_coordinate]
      change toricToOld z q y s g ((algebraMap B _ (↑(g⁻¹):B))^2*toricCoordinate z q y s g 1)=_
      rw [map_mul,map_pow,toricToOld_base,toricToOld_coordinate]
      exact scale_cancel _ _ _ (by rw [mul_comm];exact hi)

lemma toric_old_inverse (z q y s : B) (g : Bˣ) :
    (oldToToric z q y s g).comp (toricToOld z q y s g)=RingHom.id _ := by
  apply quotient_hom_ext
  · intro b; simp only [RingHom.comp_apply,toricToOld_base,oldToToric_base,RingHom.id_apply]
  · intro i
    have hi : algebraMap B (ToricAlgebra z q y s g) (g:B)*algebraMap B _ (↑(g⁻¹):B)=1 := by
      rw [←map_mul];simp
    fin_cases i
    · change oldToToric z q y s g (toricToOld z q y s g (toricCoordinate z q y s g 0))=_
      rw [toricToOld_coordinate]
      change oldToToric z q y s g ((algebraMap B _ (↑(g⁻¹):B))^2*normalizationCoordinate z q y s (g^3) 0)=_
      rw [map_mul,map_pow,oldToToric_base,oldToToric_coordinate]
      exact scale_cancel _ _ _ (by rw [mul_comm];exact hi)
    · change oldToToric z q y s g (toricToOld z q y s g (toricCoordinate z q y s g 1))=_
      rw [toricToOld_coordinate]
      change oldToToric z q y s g ((algebraMap B _ (g:B))^2*normalizationCoordinate z q y s (g^3) 1)=_
      rw [map_mul,map_pow,oldToToric_base,oldToToric_coordinate]
      exact scale_cancel _ _ _ hi

/-- An actual equivalence of finite quotient rings, with both inverse maps proved. -/
def toricOldEquiv (z q y s : B) (g : Bˣ) : ToricAlgebra z q y s g ≃+* OldAlgebra z q y s g :=
  RingEquiv.ofRingHom (toricToOld z q y s g) (oldToToric z q y s g)
    (old_toric_inverse z q y s g) (toric_old_inverse z q y s g)
end ArithCoh.Parshin.PicardToricIntegration
