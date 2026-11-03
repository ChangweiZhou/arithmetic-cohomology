import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLE
open Polynomial
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def cubeAux (r : ℤ_[3]) : ℤ_[3][X] := X+3*X^2+3*X^3-C r

lemma cubeAux_eval (r q : ℤ_[3]) : (cubeAux r).aeval q=q+3*q^2+3*q^3-r := by
  simp [cubeAux]

lemma cubeAux_derivative (r q : ℤ_[3]) :
    (cubeAux r).derivative.aeval q=1+6*q+9*q^2 := by
  simp [cubeAux,derivative_pow]
  ring

lemma triple_small (z : ℤ_[3]) : ‖3*z‖<1 := by
  have h3 : ‖(3:ℤ_[3])‖<1 := PadicInt.norm_natCast_lt_one_iff.mpr (by decide)
  rw [norm_mul]
  calc ‖(3:ℤ_[3])‖*‖z‖ ≤ ‖(3:ℤ_[3])‖*1 :=
         mul_le_mul_of_nonneg_left (PadicInt.norm_le_one z) (norm_nonneg _)
       _ < 1 := by simpa using h3

/-- Every unit of the form 1+9r has an actual cube root in Z_3, constructed
by Hensel's lemma for the auxiliary polynomial with unit derivative. -/
theorem principal_unit_cube (r : ℤ_[3]) :
    ∃ b : ℤ_[3], b^3=1+9*r ∧ IsUnit b := by
  have hd : ‖(cubeAux r).derivative.aeval r‖=1 := by
    have ht := triple_small (2*r+3*r^2)
    have hn := PadicInt.norm_add_eq_max_of_ne
      (show ‖(1:ℤ_[3])‖≠‖3*(2*r+3*r^2)‖ by simpa using ht.ne.symm)
    rw [max_eq_left (by simpa using ht.le)] at hn
    have he : 1+6*r+9*r^2=1+3*(2*r+3*r^2) := by ring
    simpa only [cubeAux_derivative,he,norm_one] using hn
  have hs : ‖(cubeAux r).aeval r‖<‖(cubeAux r).derivative.aeval r‖^2 := by
    rw [hd,cubeAux_eval]
    have he : r+3*r^2+3*r^3-r=3*(r^2+r^3) := by ring
    simpa only [he,one_pow] using triple_small (r^2+r^3)
  obtain ⟨q,hq,_,_,_⟩ := hensels_lemma hs
  rw [cubeAux_eval] at hq
  refine ⟨1+3*q,?_,PadicInt.isUnit_iff.mpr ?_⟩
  · linear_combination 9*hq
  · have ht := triple_small q
    have hn := PadicInt.norm_add_eq_max_of_ne
      (show ‖(1:ℤ_[3])‖≠‖3*q‖ by simpa using ht.ne.symm)
    rw [max_eq_left (by simpa using ht.le)] at hn
    simpa only [norm_one] using hn

/-- Exhaustive residue-class certificate, with no floating-point sampling. -/
theorem unit_residue_classes :
    ∀ t : ZMod 9, IsUnit t → ∃ k : Fin 3, ∃ c : ZMod 9,
      (c=1 ∨ c=-1) ∧ t=2^k.val*c := by
  decide

/-- The modulo-nine condition is lifted through the actual kernel of the
p-adic residue homomorphism, then solved by the constructed Hensel root. -/
theorem cube_of_mod_nine_one (t : ℤ_[3])
    (ht : PadicInt.toZModPow 2 t=1) :
    ∃ b : ℤ_[3], b^3=t ∧ IsUnit b := by
  have hm : t-1 ∈ RingHom.ker (PadicInt.toZModPow (p:=3) 2) := by
    rw [RingHom.mem_ker]
    rw [map_sub,map_one]
    exact sub_eq_zero.mpr ht
  rw [PadicInt.ker_toZModPow] at hm
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp hm
  obtain ⟨b,hb,hu⟩ := principal_unit_cube r
  refine ⟨b,?_,hu⟩
  rw [hb]
  linear_combination hr

/-- All 3-adic units have one of the three cube classes represented by 1,2,4.
The b produced here is in the original p-adic integer ring. -/
theorem all_unit_cube_classes (t : ℤ_[3]) (ht : IsUnit t) :
    ∃ k : Fin 3, ∃ b : ℤ_[3], IsUnit b ∧ t=2^k.val*b^3 := by
  let f : ℤ_[3] →+* ZMod 9 := PadicInt.toZModPow (p:=3) 2
  obtain ⟨k,c,hc,he⟩ := unit_residue_classes (f t) (ht.map f)
  have h2 : IsUnit (2:ℤ_[3]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
  have lift : ∀ e : ℤ_[3], (e=1 ∨ e=-1) → f t=f (2^k.val*e) →
      ∃ b : ℤ_[3], IsUnit b ∧ t=2^k.val*b^3 := by
    intro e hes hfe
    have heu : IsUnit e := by
      rcases hes with rfl | rfl
      · exact isUnit_one
      · exact isUnit_one.neg
    have he3 : e^3=e := by rcases hes with rfl | rfl <;> ring
    obtain ⟨v,hv⟩ := (h2.pow k.val).mul heu
    have hratio : f (t*(↑(v⁻¹):ℤ_[3]))=1 := by
      rw [map_mul,hfe,← hv,← map_mul,Units.mul_inv,map_one]
    obtain ⟨b,hb,hbu⟩ := cube_of_mod_nine_one _ hratio
    refine ⟨e*b,heu.mul hbu,?_⟩
    have hh : b^3*(v:ℤ_[3])=t := by
      rw [hb,mul_assoc,Units.inv_mul,mul_one]
    rw [mul_pow,he3]
    rw [hv] at hh
    simpa [mul_comm,mul_left_comm,mul_assoc] using hh.symm
  have hf2 : f (2:ℤ_[3])=(2:ZMod 9) := by
    calc f 2=f (1+1) := congrArg f (by ring)
         _=1+1 := by rw [map_add,map_one]
         _=2 := by ring
  rcases hc with rfl | rfl
  · obtain ⟨b,hb,heq⟩ := lift 1 (Or.inl rfl) (by simpa only [map_mul,map_pow,map_one,map_neg,hf2,mul_one,mul_neg] using he)
    exact ⟨k,b,hb,heq⟩
  · obtain ⟨b,hb,heq⟩ := lift (-1) (Or.inr rfl) (by simpa only [map_mul,map_pow,map_one,map_neg,hf2,mul_one,mul_neg] using he)
    exact ⟨k,b,hb,heq⟩

/-- The same adjoined cube root of 2 produces cube roots of every 3-adic unit.
This is uniform in t; constructing the degree-24 valued extension is separate. -/
theorem cube_root_in_extension {K : Type*} [Field K] [Algebra ℤ_[3] K]
    (alpha : K) (ha : alpha^3=algebraMap ℤ_[3] K 2)
    (t : ℤ_[3]) (ht : IsUnit t) :
    ∃ a : K, a^3=algebraMap ℤ_[3] K t ∧ IsUnit a := by
  obtain ⟨k,b,hb,he⟩ := all_unit_cube_classes t ht
  have hr : (alpha^k.val*algebraMap ℤ_[3] K b)^3=algebraMap ℤ_[3] K t := by
    rw [mul_pow,← pow_mul,Nat.mul_comm k.val 3,pow_mul alpha 3 k.val,ha,← map_pow,← map_pow,← map_mul,← he]
  refine ⟨alpha^k.val*algebraMap ℤ_[3] K b,hr,isUnit_iff_ne_zero.mpr ?_⟩
  intro hz
  have hn := (ht.map (algebraMap ℤ_[3] K)).ne_zero
  apply hn
  rw [← hr,hz,zero_pow (by decide)]

end ArithCoh.Parshin.PicardXLE
