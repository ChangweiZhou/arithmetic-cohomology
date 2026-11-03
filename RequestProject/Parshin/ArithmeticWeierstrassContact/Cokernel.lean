import RequestProject.Parshin.PetriContactNormalForm.Cokernel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.SimpleModule.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.ArithmeticWeierstrassContact
open PicardDirectDeligneSection
variable {R : Type*} [CommRing R]
/-- Actual lower-triangular integral jet map with unit diagonal factors. -/
def triangularJet (u v : Rˣ) (c s : R) : (R×R) →ₗ[R] (R×R) where
  toFun x := ((u:R)*x.1,c*x.1+(v:R)*s*x.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' a x := by ext <;> simp [smul_eq_mul] <;> ring
/-- Remove the lower-left entry by an integral row operation. -/
def jetProjection (u : Rˣ) (c s : R) : (R×R) →ₗ[R] R⧸Ideal.span {s} where
  toFun x := Ideal.Quotient.mk _ (x.2-c*((u⁻¹:Rˣ):R)*x.1)
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add]; simp [mul_add]; ring
  map_smul' a x := by
    change Ideal.Quotient.mk _ (a*x.2-c*↑(u⁻¹)* (a*x.1)) = _
    rw [show a*x.2-c*↑(u⁻¹)*(a*x.1)=a*(x.2-c*↑(u⁻¹)*x.1) by ring]
    exact (Ideal.Quotient.mkₐ R _).toLinearMap.map_smul a _
lemma jetProjection_surjective (u : Rˣ) (c s : R) :
    Function.Surjective (jetProjection u c s) := by
  intro y
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨(0,b),by simpa [jetProjection] using hb⟩
lemma jetProjection_kernel (u v : Rˣ) (c s : R) :
    LinearMap.ker (jetProjection u c s)=LinearMap.range (triangularJet u v c s) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hx
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    refine ⟨(↑(u⁻¹)*x.1,↑(v⁻¹)*b),?_⟩
    apply Prod.ext
    · simp [triangularJet,mul_assoc,←mul_assoc (u:R) ↑(u⁻¹)]
    · change c*(↑(u⁻¹)*x.1)+↑v*s*(↑(v⁻¹)*b)=x.2
      have hv : ↑v*s*(↑(v⁻¹)*b)=s*b := by
        calc
          _ = (↑v*↑(v⁻¹))*(s*b) := by ring
          _ = s*b := by simp
      rw [hv,←hb]
      ring
  · rintro ⟨y,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change c*y.1+↑v*s*y.2-c*↑(u⁻¹)*(↑u*y.1) ∈ Ideal.span {s}
    have he : c*y.1+↑v*s*y.2-c*↑(u⁻¹)*(↑u*y.1)=s*(↑v*y.2) := by
      calc
        _ = c*y.1+↑v*s*y.2-c*(↑(u⁻¹)*↑u)*y.1 := by ring
        _ = s*(↑v*y.2) := by simp; ring
    rw [he]
    exact Ideal.mem_span_singleton.mpr ⟨↑v*y.2,rfl⟩
def jetCokernelEquiv (u v : Rˣ) (c s : R) :
    ((R×R)⧸LinearMap.range (triangularJet u v c s)) ≃ₗ[R] R⧸Ideal.span {s} :=
  (Submodule.quotEquivOfEq _ _ (jetProjection_kernel u v c s).symm).trans
    ((jetProjection u c s).quotKerEquivOfSurjective (jetProjection_surjective u c s))

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev Z5 := PadicInt 5
lemma five_order : Ring.ord Z5 (5:Z5)=1 := by
  unfold Ring.ord
  change Module.length (PadicInt 5) ((PadicInt 5) ⧸ Ideal.span {((5:ℕ):PadicInt 5)})=1
  rw [←PadicInt.maximalIdeal_eq_span_p (p := 5)]
  apply Module.length_eq_one_iff.mpr
  exact isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal _).out
lemma five_power_order (m : ℕ) : Ring.ord Z5 ((5:Z5)^m)=m := by
  rw [order_power _ (mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num)) m,five_order]
  simp
lemma integer_unit (a : ℤ) (ha : ¬(5:ℤ)∣a) : IsUnit (a:Z5) := by
  by_contra h
  have hd := (PadicInt.norm_lt_one_iff_dvd (p := 5) (a:Z5)).mp (PadicInt.not_isUnit_iff.mp h)
  apply ha
  exact (PadicInt.pow_p_dvd_int_iff 1 a).mp (by simpa using hd)
def denominatorUnit (a : ℤ) (ha : ¬(5:ℤ)∣a) : Z5ˣ := (integer_unit a ha).unit
lemma denominatorUnit_value (a : ℤ) (ha : ¬(5:ℤ)∣a) :
    (denominatorUnit a ha : Z5)=(a:Z5) := (integer_unit a ha).unit_spec

def twelve : Z5ˣ := denominatorUnit 12 (by norm_num)
def oneFortyFour : Z5ˣ := denominatorUnit 144 (by norm_num)
def eightSixtyFour : Z5ˣ := denominatorUnit 864 (by norm_num)
def integralJet (m : ℕ) : (Z5×Z5) →ₗ[Z5] (Z5×Z5) :=
  triangularJet twelve⁻¹ oneFortyFour⁻¹
    (25*(5:Z5)^m*(eightSixtyFour⁻¹:Z5ˣ)) ((5:Z5)^m)
def integralJetCokernelEquiv (m : ℕ) :
    ((Z5×Z5)⧸LinearMap.range (integralJet m)) ≃ₗ[Z5]
      Z5⧸Ideal.span {(5:Z5)^m} := jetCokernelEquiv _ _ _ _
theorem integralJet_length (m : ℕ) :
    Module.length Z5 ((Z5×Z5)⧸LinearMap.range (integralJet m))=m := by
  rw [(integralJetCokernelEquiv m).length_eq]
  exact five_power_order m
def integralWronskian (m : ℕ) : Z5 :=
  ((twelve⁻¹*oneFortyFour⁻¹:Z5ˣ):Z5)*(5:Z5)^m
def integralJetMatrix (m : ℕ) : Matrix (Fin 2) (Fin 2) Z5 :=
  !![((twelve⁻¹:Z5ˣ):Z5),0;
    25*(5:Z5)^m*((eightSixtyFour⁻¹:Z5ˣ):Z5),
    ((oneFortyFour⁻¹:Z5ˣ):Z5)*(5:Z5)^m]
lemma integralJetMatrix_det (m : ℕ) :
    (integralJetMatrix m).det=integralWronskian m := by
  simp [integralJetMatrix,Matrix.det_fin_two,integralWronskian,Units.val_mul,mul_assoc]
lemma integralWronskian_order (m : ℕ) : Ring.ord Z5 (integralWronskian m)=m := by
  rw [integralWronskian,order_unit_mul,five_power_order]
lemma denominator_product : ((twelve*oneFortyFour:Z5ˣ):Z5)=1728 := by
  simp only [Units.val_mul,twelve,oneFortyFour,denominatorUnit_value]
  norm_num
theorem unbounded_integralJet_length (N : ℕ) :
    ∃ m : ℕ, 0<m ∧ (N:ℕ∞)<
      Module.length Z5 ((Z5×Z5)⧸LinearMap.range (integralJet m)) := by
  refine ⟨N+1,by omega,?_⟩
  rw [integralJet_length]
  exact_mod_cast Nat.lt_succ_self N
end ArithCoh.Parshin.ArithmeticWeierstrassContact
