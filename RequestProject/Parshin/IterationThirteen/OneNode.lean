import RequestProject.Parshin.FermatQuarticSlice.Family

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ArithCoh.Parshin.IterationThirteen
open MvPolynomial
variable {R : Type*} [CommRing R]

def node (x y z : R) : R := x^4+y^4+z^4-x*y*z*(x+y+z)
def nodeDx (x y z : R) : R := 4*x^3-y*z*(2*x+y+z)
def nodeDy (x y z : R) : R := 4*y^3-x*z*(x+2*y+z)
def nodeDz (x y z : R) : R := 4*z^3-x*y*(x+y+2*z)

def nodePolynomial : MvPolynomial (Fin 3) R :=
  X 0^4+X 1^4+X 2^4-X 0*X 1*X 2*(X 0+X 1+X 2)

theorem actual_partials (x y z : R) :
    eval ![x,y,z] nodePolynomial=node x y z ∧
    eval ![x,y,z] (pderiv 0 nodePolynomial)=nodeDx x y z ∧
    eval ![x,y,z] (pderiv 1 nodePolynomial)=nodeDy x y z ∧
    eval ![x,y,z] (pderiv 2 nodePolynomial)=nodeDz x y z := by
  simp [nodePolynomial,node,nodeDx,nodeDy,nodeDz]
  constructor
  · ring
  · constructor <;> ring

theorem node_at_one : node (1:R) 1 1=0 ∧ nodeDx (1:R) 1 1=0 ∧
    nodeDy (1:R) 1 1=0 ∧ nodeDz (1:R) 1 1=0 := by
  norm_num [node,nodeDx,nodeDy,nodeDz]

def remainderA (x y z : R) : R :=
  4*((x+y+z)^2-(x*y+x*z+y*z))
def remainderB (x y z : R) : R :=
  3*x*y*z-4*(x+y+z)*(x*y+x*z+y*z)
def remainderC (x y z : R) : R := 3*(x+y+z)*x*y*z

/-- The four-root argument reduced to an exact quadratic remainder.
This certificate requires no splitting field or chosen fourth root. -/
theorem quadratic_remainder (x y z : R) :
    remainderA x y z*x^2+remainderB x y z*x+remainderC x y z=x*nodeDx x y z ∧
    remainderA x y z*y^2+remainderB x y z*y+remainderC x y z=y*nodeDy x y z ∧
    remainderA x y z*z^2+remainderB x y z*z+remainderC x y z=z*nodeDz x y z := by
  unfold remainderA remainderB remainderC nodeDx nodeDy nodeDz
  constructor
  · ring
  · constructor <;> ring

variable {K : Type*} [Field K]

theorem quadratic_three_distinct {a b c x y z : K}
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0) (hz : a*z^2+b*z+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h1 : (x-y)*(a*(x+y)+b)=0 := by linear_combination hx-hy
  have h2 : (x-z)*(a*(x+z)+b)=0 := by linear_combination hx-hz
  have l1 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxy)
  have l2 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxz)
  have h3 : a*(y-z)=0 := by linear_combination l1-l2
  have ha := (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hyz)
  have hb : b=0 := by linear_combination l1-(x+y)*ha
  have hc : c=0 := by linear_combination hx-x^2*ha-x*hb
  exact ⟨ha,hb,hc⟩

/-- Three distinct nonzero critical coordinates are impossible in
characteristic other than three. -/
theorem critical_not_three_distinct {x y z : K} (h3 : (3:K)≠0)
    (hp : x*y*z≠0) (hx : nodeDx x y z=0) (hy : nodeDy x y z=0)
    (hz : nodeDz x y z=0) : ¬(x≠y ∧ x≠z ∧ y≠z) := by
  rintro ⟨hxy,hxz,hyz⟩
  obtain ⟨ex,ey,ez⟩ := quadratic_remainder x y z
  have qx : remainderA x y z*x^2+remainderB x y z*x+remainderC x y z=0 := by
    rw [ex,hx,mul_zero]
  have qy : remainderA x y z*y^2+remainderB x y z*y+remainderC x y z=0 := by
    rw [ey,hy,mul_zero]
  have qz : remainderA x y z*z^2+remainderB x y z*z+remainderC x y z=0 := by
    rw [ez,hz,mul_zero]
  obtain ⟨_,hb,hc⟩ := quadratic_three_distinct hxy hxz hyz qx qy qz
  have hs : x+y+z=0 := by
    have hh : (3:K)*(x+y+z)*(x*y*z)=0 := by
      unfold remainderC at hc
      linear_combination hc
    have hh' := (mul_eq_zero.mp hh).resolve_right hp
    exact (mul_eq_zero.mp hh').resolve_left h3
  have hh : (3:K)*(x*y*z)=0 := by
    unfold remainderB at hb
    rw [hs] at hb
    linear_combination hb
  exact hp ((mul_eq_zero.mp hh).resolve_left h3)

theorem critical_coordinates_nonzero {x y z : K} (h4 : (4:K)≠0)
    (hnz : x≠0 ∨ y≠0 ∨ z≠0) (hx : nodeDx x y z=0)
    (hy : nodeDy x y z=0) (hz : nodeDz x y z=0) : x≠0 ∧ y≠0 ∧ z≠0 := by
  have hzeroX : x=0 → y=0 ∧ z=0 := by
    intro h
    have hy' : 4*y^3=0 := by simpa [nodeDy,h] using hy
    have hz' : 4*z^3=0 := by simpa [nodeDz,h] using hz
    exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy').resolve_left h4),
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz').resolve_left h4)⟩
  have hzeroY : y=0 → x=0 ∧ z=0 := by
    intro h
    have hx' : 4*x^3=0 := by simpa [nodeDx,h] using hx
    have hz' : 4*z^3=0 := by simpa [nodeDz,h] using hz
    exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx').resolve_left h4),
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz').resolve_left h4)⟩
  have hzeroZ : z=0 → x=0 ∧ y=0 := by
    intro h
    have hx' : 4*x^3=0 := by simpa [nodeDx,h] using hx
    have hy' : 4*y^3=0 := by simpa [nodeDy,h] using hy
    exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx').resolve_left h4),
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy').resolve_left h4)⟩
  constructor
  · intro h
    obtain ⟨ey,ez⟩ := hzeroX h
    exact hnz.elim (fun a => a h) (fun a => a.elim (fun b => b ey) (fun b => b ez))
  · constructor
    · intro h
      obtain ⟨ex,ez⟩ := hzeroY h
      exact hnz.elim (fun a => a ex) (fun a => a.elim (fun b => b h) (fun b => b ez))
    · intro h
      obtain ⟨ex,ey⟩ := hzeroZ h
      exact hnz.elim (fun a => a ex) (fun a => a.elim (fun b => b ey) (fun b => b h))

theorem equal_pair_critical {a z : K} (h2 : (2:K)≠0) (h5 : (5:K)≠0)
    (ha : a≠0) (hx : nodeDx a a z=0) (hz : nodeDz a a z=0) : z=a := by
  have hh : a*((a-z)*(4*a+z))=0 := by
    unfold nodeDx at hx
    linear_combination hx
  have hh' := (mul_eq_zero.mp hh).resolve_left ha
  rcases mul_eq_zero.mp hh' with hsame | hother
  · exact (sub_eq_zero.mp hsame).symm
  · have hval : z= -4*a := by linear_combination hother
    have h250 : (-250:K)≠0 := by
      convert neg_ne_zero.mpr (mul_ne_zero h2 (pow_ne_zero 3 h5)) using 1 <;> norm_num
    have hpow : (-250:K)*a^3=0 := by
      unfold nodeDz at hz
      rw [hval] at hz
      linear_combination hz
    exact False.elim (ha (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hpow).resolve_left h250)))

/-- Uniform projective critical-locus classification over every field with
2,3,5 nonzero, including all algebraic closures in these characteristics.
No table of prime samples or irreducibility hypothesis is used. -/
theorem critical_classification {x y z : K}
    (h2 : (2:K)≠0) (h3 : (3:K)≠0) (h5 : (5:K)≠0)
    (hnz : x≠0 ∨ y≠0 ∨ z≠0) (hx : nodeDx x y z=0)
    (hy : nodeDy x y z=0) (hz : nodeDz x y z=0) : x=y ∧ y=z := by
  have h4 : (4:K)≠0 := by convert mul_ne_zero h2 h2 using 1 <;> norm_num
  obtain ⟨nx,ny,nz⟩ := critical_coordinates_nonzero h4 hnz hx hy hz
  by_cases hxy : x=y
  · subst y
    exact ⟨rfl,(equal_pair_critical h2 h5 nx hx hz).symm⟩
  by_cases hxz : x=z
  · subst z
    have hdx : nodeDx x x y=0 := by
      unfold nodeDx nodeDz at *
      linear_combination hx
    have hdz : nodeDz x x y=0 := by
      unfold nodeDz nodeDy at *
      linear_combination hy
    have hsame := equal_pair_critical h2 h5 nx hdx hdz
    exact ⟨hsame.symm,hsame⟩
  by_cases hyz : y=z
  · subst z
    have hdx : nodeDx y y x=0 := by
      unfold nodeDx nodeDy at *
      linear_combination hy
    have hdz : nodeDz y y x=0 := by
      unfold nodeDz nodeDx at *
      linear_combination hx
    have hsame := equal_pair_critical h2 h5 ny hdx hdz
    exact ⟨hsame,rfl⟩
  exact False.elim (critical_not_three_distinct h3 (mul_ne_zero (mul_ne_zero nx ny) nz)
    hx hy hz ⟨hxy,hxz,hyz⟩)

theorem critical_classification_prime {p : ℕ} [CharP K p] (hp : 7≤p)
    {x y z : K} (hnz : x≠0 ∨ y≠0 ∨ z≠0) (hx : nodeDx x y z=0)
    (hy : nodeDy x y z=0) (hz : nodeDz x y z=0) : x=y ∧ y=z := by
  have hsmall (n : ℕ) (hn : 0<n) (hlo : n<p) : (n:K)≠0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt hn hlo
  exact critical_classification (hsmall 2 (by norm_num) (by omega))
    (hsmall 3 (by norm_num) (by omega)) (hsmall 5 (by norm_num) (by omega)) hnz hx hy hz

end ArithCoh.Parshin.IterationThirteen
