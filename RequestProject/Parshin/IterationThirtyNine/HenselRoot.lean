import RequestProject.Parshin.IterationThirtyNine.BranchAlgebra
import Mathlib.NumberTheory.Padics.Hensel
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyNine
open Polynomial ArithCoh.Parshin.IterationThirtySeven
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
def rootPolynomial (j : ℤ) : ℤ[X] := X^3+C (coefficientA j)*X+C (coefficientB j)

theorem odd_coefficientA {j : ℤ} (hj : Odd j) : Odd (coefficientA j) := by
  have hu : Odd (j-1728) := by obtain ⟨k,hk⟩:=hj;exact ⟨k-864,by omega⟩
  exact ((by decide : Odd (-3:ℤ)).mul hj).mul hu

theorem dyadic_coefficient_norms {j : ℤ} (hj : Odd j) :
    ‖((coefficientA j:ℤ):ℤ_[2])‖=1 ∧ ‖((coefficientB j:ℤ):ℤ_[2])‖<1 := by
  constructor
  · apply PadicInt.norm_intCast_eq_one_iff.mpr
    obtain ⟨k,hk⟩ := odd_coefficientA hj
    exact ⟨1,-k,by rw [hk];ring⟩
  · apply PadicInt.norm_intCast_lt_one_iff.mpr
    refine ⟨-(j*(j-1728)^2),?_⟩
    unfold coefficientB;ring

/-- Actual p-adic Hensel root, with uniqueness in the even residue class
expressed by the exact p-adic open unit ball. -/
theorem unique_even_hensel_root {j : ℤ} (hj : Odd j) :
    ∃ r : ℤ_[2], cubic (j:ℤ_[2]) r=0 ∧ ‖r‖<1 ∧
      ‖rootDerivative (j:ℤ_[2]) r‖=1 ∧
      ∀ z : ℤ_[2], cubic (j:ℤ_[2]) z=0 → ‖z‖<1 → z=r := by
  have hn := dyadic_coefficient_norms hj
  have he : (rootPolynomial j).aeval (0:ℤ_[2])=((coefficientB j:ℤ):ℤ_[2]) := by
    simp [rootPolynomial]
  have hd : (rootPolynomial j).derivative.aeval (0:ℤ_[2])=((coefficientA j:ℤ):ℤ_[2]) := by
    simp [rootPolynomial,map_ofNat]
  have hh : ‖(rootPolynomial j).aeval (0:ℤ_[2])‖<
      ‖(rootPolynomial j).derivative.aeval (0:ℤ_[2])‖^2 := by
    rw [he,hd,hn.1,one_pow];exact hn.2
  obtain ⟨r,hr,hnr,hdr,huniq⟩ := hensels_lemma hh
  have hev (z : ℤ_[2]) : (rootPolynomial j).aeval z=cubic (j:ℤ_[2]) z := by
    simp [rootPolynomial,cubic,coefficientA,coefficientB,map_ofNat]
  have hdev (z : ℤ_[2]) : (rootPolynomial j).derivative.aeval z=
      rootDerivative (j:ℤ_[2]) z := by
    simp [rootPolynomial,rootDerivative,coefficientA,map_ofNat]
  refine ⟨r,by rwa [hev] at hr,?_,?_,?_⟩
  · simpa [hd,hn.1] using hnr
  · rw [hd,hn.1,hdev] at hdr
    exact hdr
  · intro z hz hzball
    apply huniq z
    · rwa [hev]
    · simpa [hd,hn.1] using hzball
end ArithCoh.Parshin.IterationThirtyNine
