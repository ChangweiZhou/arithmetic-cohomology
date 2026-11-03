import Mathlib.Tactic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.Polynomial.AlgebraMap
/-! Universal correspondence and cycle algebra for the proposed actual Chow
construction. This module does not invent Chow groups: all modules, realization
maps and geometric correspondence identities are explicit inputs. Deninger--Murre,
Poincare and projection-formula realizations are external obligations. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.GlobalConjugacy.CanonicalCycleAlgebra

def spectral : ℚ[X] := (X-1)*(X-2)*(X-4)*(X-8)*(X-16)
def middle : ℚ[X] := (X-1)*(X-2)*(X-8)*(X-16)*C (1/288)

theorem middle_at_one : middle.eval 1=0 := by norm_num [middle]
theorem middle_at_two : middle.eval 2=0 := by norm_num [middle]
theorem middle_at_four : middle.eval 4=1 := by norm_num [middle]
theorem middle_at_eight : middle.eval 8=0 := by norm_num [middle]
theorem middle_at_sixteen : middle.eval 16=0 := by norm_num [middle]

theorem spectral_certificate : middle^2-middle = spectral*
    ((X^3-23*X^2+110*X+8)*C (1/82944)) := by
  have hs : (C (1/288) : ℚ[X])^2=C (1/82944) := by
    rw [← C_pow]
    congr 1
    norm_num
  have hh : (C (1/288) : ℚ[X])=288*C (1/82944) := by
    change C (1/288)=C (288:ℚ)*C (1/82944)
    rw [← C_mul]
    congr 1
    norm_num
  unfold middle spectral
  linear_combination ((X-1)*(X-2)*(X-8)*(X-16))^2*hs -
    ((X-1)*(X-2)*(X-8)*(X-16))*hh

/-- Applies to an actual noncommutative correspondence algebra once its
Deninger--Murre spectral annihilation is supplied. -/
theorem middle_idempotent {R : Type*} [Ring R] [Algebra ℚ R] (t : R)
    (h : aeval t spectral=0) : (aeval t middle)^2=aeval t middle := by
  have hc := congrArg (aeval t) spectral_certificate
  simp only [map_sub, map_pow, map_mul] at hc
  rw [h, zero_mul] at hc
  exact sub_eq_zero.mp hc

section TensorProjector
open scoped TensorProduct
variable {V P : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup P] [Module ℚ P]

def tensorProjector (e : V →ₗ[ℚ] V) (p : P →ₗ[ℚ] P) :
    V ⊗[ℚ] P →ₗ[ℚ] V ⊗[ℚ] P := TensorProduct.map e p

theorem tensor_idempotent (e : V →ₗ[ℚ] V) (p : P →ₗ[ℚ] P)
    (he : e.comp e=e) (hp : p.comp p=p) :
    (tensorProjector e p).comp (tensorProjector e p)=tensorProjector e p := by
  ext x y
  have hx := LinearMap.congr_fun he x
  have hy := LinearMap.congr_fun hp y
  simp only [LinearMap.comp_apply] at hx hy
  simp [tensorProjector, TensorProduct.map_tmul, LinearMap.comp_apply, hx, hy]
end TensorProjector

section Cycles
variable {M H : Type*} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H]

def projected (p : M →ₗ[ℚ] M) (x : M) : M := (1/64 : ℚ) • p x

theorem primitive_idempotent (p e : M →ₗ[ℚ] M)
    (hp : p.comp p=p) (he : e.comp e=e)
    (hpe : p.comp e=e) (hep : e.comp p=e) :
    (p-e).comp (p-e)=p-e := by
  ext x
  have h1 := LinearMap.congr_fun hp x
  have h2 := LinearMap.congr_fun he x
  have h3 := LinearMap.congr_fun hpe x
  have h4 := LinearMap.congr_fun hep x
  simp only [LinearMap.comp_apply] at h1 h2 h3 h4
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  rw [h1,h2,h3,h4]
  abel

theorem primitive_kills_theta (p e : M →ₗ[ℚ] M)
    (he : e.comp e=e) (hpe : p.comp e=e) : (p-e).comp e=0 := by
  ext x
  have h1 := LinearMap.congr_fun he x
  have h2 := LinearMap.congr_fun hpe x
  simp only [LinearMap.comp_apply] at h1 h2
  simp [LinearMap.comp_apply, h1, h2]

theorem projected_homologically_trivial (p : M →ₗ[ℚ] M) (cl : M →ₗ[ℚ] H)
    (h : cl.comp p=0) (x : M) : cl (projected p x)=0 := by
  have hx := LinearMap.congr_fun h x
  simpa [projected, map_smul] using congrArg ((1/64 : ℚ) • ·) hx

theorem projected_fixed (p : M →ₗ[ℚ] M) (hp : p.comp p=p) (x : M) :
    p (projected p x)=projected p x := by
  have hx := LinearMap.congr_fun hp x
  simpa [projected, map_smul] using congrArg ((1/64 : ℚ) • ·) hx

theorem canonical_normalization (p : M →ₗ[ℚ] M) (canonical based : M)
    (hscale : p canonical=(64 : ℚ) • p based) : projected p canonical=p based := by
  simp [projected, hscale, smul_smul]

theorem ceresa_half (p inv : M →ₗ[ℚ] M) (x : M)
    (hodd : p (inv x)=-p x) :
    projected p x=(1/128 : ℚ) • p (x-inv x) := by
  simp only [projected, map_sub, hodd, sub_neg_eq_add]
  rw [← two_smul ℚ (p x), smul_smul]
  norm_num

theorem projected_difference (p : M →ₗ[ℚ] M) (target source : M) :
    projected p target-projected p source=projected p (target-source) := by
  simp [projected, smul_sub]

/-- Projection formula is retained as a checked interface; no primitive
Neron--Severi divisor is asserted to exist for the current surface. -/
theorem divisor_channel (p channel : M →ₗ[ℚ] M) (extract : M →ₗ[ℚ] H)
    (insert : H →ₗ[ℚ] M) (d : ℚ)
    (hretain : channel.comp p=channel)
    (hformula : channel=(1/d) • insert.comp extract) (x : M) :
    channel (projected p x)=(1/d) • insert ((1/64 : ℚ) • extract x) := by
  have hc := LinearMap.congr_fun hretain x
  simp only [LinearMap.comp_apply] at hc
  simp only [projected, map_smul]
  rw [hc, hformula]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_smul]
  rw [mul_comm]
def ellipticPoint (extract : M →ₗ[ℚ] H) (canonical : M) : H :=
  (1/64 : ℚ) • extract canonical

theorem ellipticPoint_degree_zero (extract : M →ₗ[ℚ] H) (degree : H →ₗ[ℚ] ℚ)
    (canonical : M) (intersection : ℚ) (hprim : intersection=0)
    (hdegree : degree (extract canonical)=32*intersection) :
    degree (ellipticPoint extract canonical)=0 := by
  simp [ellipticPoint, map_smul, hdegree, hprim]

theorem elliptic_component (p channel : M →ₗ[ℚ] M) (extract : M →ₗ[ℚ] H)
    (insert : H →ₗ[ℚ] M) (d : ℚ)
    (hretain : channel.comp p=channel)
    (hformula : channel=(1/d) • insert.comp extract) (canonical : M) :
    channel (projected p canonical)=(1/d) • insert (ellipticPoint extract canonical) :=
  divisor_channel p channel extract insert d hretain hformula canonical

end Cycles

theorem canonical_h3_scale : (4:ℚ)^(2*3-3)=64 := by norm_num
theorem canonical_h4_scale : (4:ℚ)^(2*3-4)=16 := by norm_num
theorem poincare_transfer_coefficient : (8:ℚ)/(2^2*2)=1 := by norm_num
theorem primitive_degree_zero (intersection : ℚ) (h : intersection=0) :
    (1/64 : ℚ)*(32*intersection)=0 := by rw [h]; norm_num

theorem theta_projector_idempotent (thetaSquare : ℚ) (h : thetaSquare=2) :
    (1/2 : ℚ)^2*thetaSquare=1/2 := by rw [h]; norm_num
theorem divisor_projector_idempotent (d : ℚ) (hd : d ≠ 0) : (1/d)^2*d=1/d := by
  field_simp

end ArithCoh.Parshin.GlobalConjugacy.CanonicalCycleAlgebra
