import RequestProject.Parshin.PicardXLB2.NormalizationLift
import RequestProject.Parshin.PicardXLB2.NormalizationRelations

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardTerminalGeometry
open PicardXLB2
variable {B : Type*} [CommRing B]

def recoveredU (z y : Bˣ) : Bˣ := y^2*z⁻¹
def recoveredV (z y s : Bˣ) : Bˣ := s*(recoveredU z y)⁻¹

theorem recovery_on_units (z q y s c : Bˣ)
    (hb : z*q=s^3) (hy : y^3=z^2*c) :
    recoveredU z y^3=z*c^2 ∧
    q=c^2*recoveredV z y s^3 ∧
    y*c=recoveredU z y^2 ∧ recoveredU z y*recoveredV z y s=s := by
  have hu : recoveredU z y^3=z*c^2 := by
    calc
      _=(y^3)^2*(z⁻¹)^3 := by unfold recoveredU; simp only [mul_pow]; group
      _=(z^2*c)^2*(z⁻¹)^3 := by rw [hy]
      _=(z^2)^2*(z⁻¹)^3*c^2 := by simp only [mul_pow, mul_assoc, mul_left_comm, mul_comm]
      _=z*c^2 := by congr 1; group
  refine ⟨hu,?_,?_,?_⟩
  · symm
    calc
      c^2*recoveredV z y s^3=c^2*s^3*(recoveredU z y^3)⁻¹ := by
        unfold recoveredV; simp only [mul_pow]; simp [mul_assoc, mul_left_comm, mul_comm]
      _=c^2*(z*q)*(z*c^2)⁻¹ := by rw [←hb,hu]
      _=q := by simp [mul_assoc, mul_left_comm, mul_comm]
  · symm
    calc
      recoveredU z y^2=y*y^3*(z⁻¹)^2 := by unfold recoveredU; simp only [mul_pow]; group
      _=y*(z^2*c)*(z⁻¹)^2 := by rw [hy]
      _=y*c := by simp [mul_pow, mul_assoc, mul_left_comm, mul_comm]
  · unfold recoveredV; simp [mul_comm]

/-- At an invertible smoothing parameter, the cover equations produce all needed units. -/
theorem source_units (z q y s : B) (c : Bˣ) (hs : IsUnit s)
    (hb : z*q=s^3) (hy : y^3=z^2*(c:B)) :
    IsUnit z ∧ IsUnit q ∧ IsUnit y := by
  have hprod : IsUnit (z*q) := hb.symm ▸ hs.pow 3
  have hzq := (Commute.all z q).isUnit_mul_iff.mp hprod
  have hy3 : IsUnit (y^3) := hy.symm ▸ (hzq.1.pow 2).mul c.isUnit
  exact ⟨hzq.1,hzq.2,(isUnit_pow_iff (by decide : 3 ≠ 0)).mp hy3⟩

abbrev UnitNormalization (z q y s c : Bˣ) :=
  NormalizationAlgebra (z:B) (q:B) (y:B) (s:B) c

def unitInverse (z q y s c : Bˣ) (hb : z*q=s^3) (hy : y^3=z^2*c) :
    UnitNormalization z q y s c →+* B :=
  normalizationLift (RingHom.id B) (z:B) (q:B) (y:B) (s:B) c
    (recoveredU z y:B) (recoveredV z y s:B)
    (by simpa using congrArg Units.val (recovery_on_units z q y s c hb hy).1)
    (by
      have h := (recovery_on_units z q y s c hb hy).2.1
      have h' : recoveredV z y s^3=q*(c⁻¹)^2 := by rw [h]; simp [mul_pow, mul_assoc, mul_left_comm, mul_comm]
      simpa using congrArg Units.val h')
    (by simpa using (congrArg Units.val (recovery_on_units z q y s c hb hy).2.2.1).symm)
    (by simpa using congrArg Units.val (recovery_on_units z q y s c hb hy).2.2.2)

lemma unitInverse_base (z q y s c : Bˣ) (hb : z*q=s^3) (hy : y^3=z^2*c) (b : B) :
    unitInverse z q y s c hb hy (algebraMap B _ b)=b := by
  exact normalizationLift_base _ _ _ _ _ _ _ _ _ _ _ _ b

lemma unitInverse_coordinate (z q y s c : Bˣ) (hb : z*q=s^3) (hy : y^3=z^2*c)
    (i : Fin 2) : unitInverse z q y s c hb hy
      (normalizationCoordinate (z:B) (q:B) (y:B) (s:B) c i)=
      ![(recoveredU z y:B),(recoveredV z y s:B)] i := by
  exact normalizationLift_coordinate _ _ _ _ _ _ _ _ _ _ _ _ i

/-- Actual candidate coordinates are images of the recovered source units. -/
theorem coordinates_recovered (z q y s c : Bˣ) (hb : z*q=s^3) (hy : y^3=z^2*c) :
    let f := algebraMap B (UnitNormalization z q y s c)
    let u := normalizationCoordinate (z:B) (q:B) (y:B) (s:B) c 0
    let v := normalizationCoordinate (z:B) (q:B) (y:B) (s:B) c 1
    u=f (recoveredU z y:B) ∧ v=f (recoveredV z y s:B) := by
  dsimp
  let f := algebraMap B (UnitNormalization z q y s c)
  let a := f (recoveredU z y:B)
  let b := f (recoveredV z y s:B)
  let u := normalizationCoordinate (z:B) (q:B) (y:B) (s:B) c 0
  let v := normalizationCoordinate (z:B) (q:B) (y:B) (s:B) c 1
  have he := normalization_equations (z:B) (q:B) (y:B) (s:B) c
  have hr := recovery_on_units z q y s c hb hy
  have hu2 : u^2=a^2 := by
    have h := congrArg f (congrArg Units.val hr.2.2.1)
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow] at h
    simpa [u,a] using he.2.2.1.symm.trans h
  have hu3 : u^3=a^3 := by
    have h := congrArg f (congrArg Units.val hr.1)
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow] at h
    simpa [u,a] using he.1.symm.trans h.symm
  have hunit : IsUnit a := (recoveredU z y).isUnit.map f
  have hua : u=a := by
    apply (hunit.pow 2).mul_right_cancel
    calc
      u*a^2=u*u^2 := by rw [hu2]
      _=u^3 := by ring
      _=a^3 := hu3
      _=a*a^2 := by ring
  refine ⟨hua,?_⟩
  apply hunit.mul_left_cancel
  have hab : a*b=f (s:B) := by
    simpa [a,b,map_mul] using congrArg f (congrArg Units.val hr.2.2.2)
  calc
    a*v=u*v := by rw [hua]
    _=f (s:B) := he.2.2.2
    _=a*b := hab.symm

/-- Ring equivalence of the actual finite presentation; no abstract isomorphism premise. -/
def unitNormalizationEquiv (z q y s c : Bˣ) (hb : z*q=s^3) (hy : y^3=z^2*c) :
    UnitNormalization z q y s c ≃+* B where
  toFun := unitInverse z q y s c hb hy
  invFun := algebraMap B _
  left_inv := by
    intro n
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective n
    induction p using MvPolynomial.induction_on with
    | C b => exact congrArg (algebraMap B _) (unitInverse_base z q y s c hb hy b)
    | add p q hp hq => simpa only [map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,map_mul,hp]
      have hh := coordinates_recovered z q y s c hb hy
      have hi : algebraMap B _ (unitInverse z q y s c hb hy
          (normalizationCoordinate (z:B) (q:B) (y:B) (s:B) c i))=
          normalizationCoordinate (z:B) (q:B) (y:B) (s:B) c i := by
        rw [unitInverse_coordinate]
        fin_cases i
        · exact hh.1.symm
        · exact hh.2.symm
      exact congrArg _ hi
  right_inv := unitInverse_base z q y s c hb hy
  map_mul' := (unitInverse z q y s c hb hy).map_mul
  map_add' := (unitInverse z q y s c hb hy).map_add

/-- Invertibility of the smoothing parameter alone is sufficient on the source chart. -/
def normalizationEquivOfParameterUnit (z q y s : B) (c : Bˣ)
    (hs : IsUnit s) (hb : z*q=s^3) (hy : y^3=z^2*(c:B)) :
    NormalizationAlgebra z q y s c ≃+* B := by
  obtain ⟨hz,hq,hyu⟩ := source_units z q y s c hs hb hy
  have hb' : hz.unit*hq.unit=hs.unit^3 := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec] using hb
  have hy' : hyu.unit^3=hz.unit^2*c := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec] using hy
  simpa only [UnitNormalization, IsUnit.unit_spec] using
    unitNormalizationEquiv hz.unit hq.unit hyu.unit hs.unit c hb' hy'

end ArithCoh.Parshin.PicardTerminalGeometry
