import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra
import Mathlib.RingTheory.Etale.StandardEtale

/-! A constructed finite free etale cube-unit extension when three is a unit.
This constructs the algebraic extension; Hensel/completion compatibility is separate. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardToricIntegration
open FermatTameNormalization Polynomial
variable {B : Type*} [CommRing B] [Nontrivial B]

abbrev CubeExtension (c : Bˣ) := KummerAlgebra B 3 (c:B)
def cubeRoot (c : Bˣ) : CubeExtension c := kummerRoot B 3 (c:B)
lemma cubeRoot_cube (c : Bˣ) : cubeRoot c^3=algebraMap B (CubeExtension c) (c:B) :=
  kummerRoot_pow B 3 (c:B)
lemma cubeRoot_isUnit (c : Bˣ) : IsUnit (cubeRoot c) := by
  have h : IsUnit (cubeRoot c^3) := (cubeRoot_cube c).symm ▸ c.isUnit.map (algebraMap B _)
  exact (isUnit_pow_iff (by decide : 3 ≠ 0)).mp h
def cubeRootUnit (c : Bˣ) : (CubeExtension c)ˣ := (cubeRoot_isUnit c).unit
lemma cubeRootUnit_cube (c : Bˣ) : (cubeRootUnit c:CubeExtension c)^3=algebraMap B _ (c:B) := by
  rw [cubeRootUnit,IsUnit.unit_spec,cubeRoot_cube]
theorem cubeExtension_finite (c : Bˣ) : Module.Finite B (CubeExtension c) :=
  kummer_finite B 3 (c:B) (by norm_num)
theorem cubeExtension_free (c : Bˣ) : Module.Free B (CubeExtension c) :=
  Module.Free.of_basis (kummerBasis B 3 (c:B) (by norm_num))
theorem cubeExtension_rank (c : Bˣ) [StrongRankCondition B] : Module.finrank B (CubeExtension c)=3 :=
  kummer_finrank B 3 (c:B) (by norm_num)

/-- An explicit Bezout certificate for the derivative of X³-c. -/
def cubeEtalePair (c t : Bˣ) (ht : (t:B)=3) : StandardEtalePair B where
  f := kummerPolynomial B 3 (c:B)
  monic_f := kummerPolynomial_monic B 3 (c:B) (by norm_num)
  g := 1
  cond := by
    refine ⟨C (↑(c⁻¹):B)*C (↑(t⁻¹):B)*X,-C (↑(c⁻¹):B),0,?_⟩
    have hc : C (c:B)*C (↑(c⁻¹):B)=(1:B[X]) := by rw [←map_mul];simp
    have h3 : (3:B[X])*C (↑(t⁻¹):B)=1 := by
      rw [←show C (3:B)=(3:B[X]) from map_ofNat C 3,←ht,←map_mul];simp
    norm_num only [kummerPolynomial,derivative_sub,derivative_X_pow,derivative_C,
      sub_zero,Nat.cast_ofNat,pow_zero]
    rw [show C (3:B)=(3:B[X]) from map_ofNat C 3]
    linear_combination X^3*C (↑(c⁻¹):B)*h3 + hc

/-- Actual etaleness of the constructed cube-root algebra, not a simple-root premise. -/
theorem cubeExtension_etale (c t : Bˣ) (ht : (t:B)=3) : Algebra.Etale B (CubeExtension c) := by
  let P := cubeEtalePair c t ht
  let A := CubeExtension c
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by change IsUnit (AdjoinRoot.mk P.f 1);simp
  let e := (IsLocalization.atUnit (AdjoinRoot P.f)
    (Localization.Away (AdjoinRoot.mk P.f P.g)) (AdjoinRoot.mk P.f P.g) hu).restrictScalars B
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans e.symm)
end ArithCoh.Parshin.PicardToricIntegration
