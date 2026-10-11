import RequestProject.Parshin.PicardXLB2.NormalizationLift
import RequestProject.Parshin.PicardXLB2.NormalizationRelations

/-! The cube-unit toric presentation and its explicit equivalence with XL-B2.
These are polynomial quotient algebras, not asserted completed local rings. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardToricIntegration
open MvPolynomial
variable {B : Type*} [CommRing B]

def toricRelations (z q y s : B) (g : Bˣ) : Fin 4 → MvPolynomial (Fin 2) B :=
  ![X 0^3-C z, X 1^3-C q, C (g:B)*X 0^2-C y, X 0*X 1-C s]
def toricIdeal (z q y s : B) (g : Bˣ) : Ideal (MvPolynomial (Fin 2) B) :=
  Ideal.span (Set.range (toricRelations z q y s g))
abbrev ToricAlgebra (z q y s : B) (g : Bˣ) :=
  MvPolynomial (Fin 2) B ⧸ toricIdeal z q y s g
def toricCoordinate (z q y s : B) (g : Bˣ) (i : Fin 2) : ToricAlgebra z q y s g :=
  Ideal.Quotient.mk _ (X i)
lemma toric_relation_zero (z q y s : B) (g : Bˣ) (i : Fin 4) :
    Ideal.Quotient.mk (toricIdeal z q y s g) (toricRelations z q y s g i)=0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_range_self i)

theorem toric_equations (z q y s : B) (g : Bˣ) :
    let f := algebraMap B (ToricAlgebra z q y s g)
    let u := toricCoordinate z q y s g 0
    let v := toricCoordinate z q y s g 1
    u^3=f z ∧ v^3=f q ∧ f (g:B)*u^2=f y ∧ u*v=f s := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply sub_eq_zero.mp
  · simpa [toricRelations,toricCoordinate] using toric_relation_zero z q y s g 0
  · simpa [toricRelations,toricCoordinate] using toric_relation_zero z q y s g 1
  · simpa [toricRelations,toricCoordinate] using toric_relation_zero z q y s g 2
  · simpa [toricRelations,toricCoordinate] using toric_relation_zero z q y s g 3

def toricLift {A : Type*} [CommRing A] (f : B →+* A)
    (z q y s : B) (g : Bˣ) (u v : A)
    (hu : u^3=f z) (hv : v^3=f q) (hy : f (g:B)*u^2=f y) (hs : u*v=f s) :
    ToricAlgebra z q y s g →+* A :=
  Ideal.Quotient.lift _ (eval₂Hom f ![u,v]) (by
    have hi : toricIdeal z q y s g ≤ RingHom.ker (eval₂Hom f ![u,v]) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply RingHom.mem_ker.mpr
      fin_cases i
      · simpa [toricRelations] using sub_eq_zero.mpr hu
      · simpa [toricRelations] using sub_eq_zero.mpr hv
      · simpa [toricRelations] using sub_eq_zero.mpr hy
      · simpa [toricRelations] using sub_eq_zero.mpr hs
    exact fun _ h => RingHom.mem_ker.mp (hi h))

lemma toricLift_base {A : Type*} [CommRing A] (f : B →+* A)
    (z q y s : B) (g : Bˣ) (u v : A)
    (hu : u^3=f z) (hv : v^3=f q) (hy : f (g:B)*u^2=f y) (hs : u*v=f s) (b : B) :
    toricLift f z q y s g u v hu hv hy hs (algebraMap B _ b)=f b := by
  rw [←Ideal.Quotient.mk_algebraMap]
  simp [toricLift]
lemma toricLift_coordinate {A : Type*} [CommRing A] (f : B →+* A)
    (z q y s : B) (g : Bˣ) (u v : A)
    (hu : u^3=f z) (hv : v^3=f q) (hy : f (g:B)*u^2=f y) (hs : u*v=f s) (i : Fin 2) :
    toricLift f z q y s g u v hu hv hy hs (toricCoordinate z q y s g i)=![u,v] i := by
  simp [toricLift,toricCoordinate]

/-- Every element of the toric quotient is integral over its coefficient ring. -/
lemma toric_integral (z q y s : B) (g : Bˣ) : Algebra.IsIntegral B (ToricAlgebra z q y s g) := by
  have hi (i : Fin 2) : IsIntegral B (toricCoordinate z q y s g i) := by
    have he := toric_equations z q y s g
    fin_cases i
    · exact PicardXLB.integral_cube_root _ _ he.1
    · exact PicardXLB.integral_cube_root _ _ he.2.1
  constructor
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C b => exact isIntegral_algebraMap
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul] using hp.mul (hi i)

theorem toric_finite (z q y s : B) (g : Bˣ) : Module.Finite B (ToricAlgebra z q y s g) := by
  letI := toric_integral z q y s g
  exact Algebra.IsIntegral.finite

/-- The six-power old-coordinate change uses only the cube root unit. -/
theorem old_coordinate_equations {A : Type*} [CommRing A]
    (g : Aˣ) (u v z q y s : A)
    (hu : u^3=z) (hv : v^3=q) (hy : (g:A)*u^2=y) (hs : u*v=s) :
    ((g:A)^2*u)^3=z*((g:A)^3)^2 ∧
    q=((g:A)^3)^2*((↑(g⁻¹):A)^2*v)^3 ∧
    y*(g:A)^3=((g:A)^2*u)^2 ∧
    ((g:A)^2*u)*((↑(g⁻¹):A)^2*v)=s := by
  have hg : (g:A)*(↑(g⁻¹):A)=1 := g.val_inv
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_pow,hu]; ring
  · rw [mul_pow,hv]
    calc
      q=q*((g:A)*(↑(g⁻¹):A))^6 := by rw [hg];ring
      _=_ := by ring
  · rw [←hy];ring
  · calc
      _=(u*v)*((g:A)*(↑(g⁻¹):A))^2 := by ring
      _=s := by rw [hg,hs];ring
end ArithCoh.Parshin.PicardToricIntegration
