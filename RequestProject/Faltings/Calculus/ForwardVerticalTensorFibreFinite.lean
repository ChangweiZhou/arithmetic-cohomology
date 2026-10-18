import RequestProject.Faltings.Calculus.ForwardVerticalTensorKernel
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-!
# Faltings 1984 §2: the TRUE finite flat algebra fibre is a FINITE RING

The earlier DRR finite algebra B/O_K satisfies Module.Finite O_K B.
At a nonzero base prime v, its TRUE affine fibre ring is

    T_v := B ⊗_(O_K) (O_K/v).

This is not merely Artinian: it is a FINITE SET, because:
* O_K/v is finite (existing Mathlib number-field ideal theorem);
* T_v is finitely generated as an O_K-module (existing tensor
  product Module.Finite producer);
* by scalar extension along O_K -> O_K/v, T_v is finitely
  generated as an O_K/v-module;
* a finite module over a finite ring is a finite set.

Thus all its ordinary quotient rings by ideals, including the
residue quotients of its closed points, are finite sets. This
removes the earlier need to assume arbitrary residue weights
on the affine fibre once the still-open SCHEME-TO-AFFINE
fibre-stalk comparison is constructed.

The local scheme ring comparison itself is deliberately not
invented here: identifying the actual surface meeting W=E_v
with Spec T_v and localizing its points remains the precise
affine geometry predecessor.

The quotient-tensor equivalence and finite ideals are
REUSED from pinned Mathlib, not re-proved.
Narrow source draft only; Lean/kernel verification pending.
-/

set_option autoImplicit false
noncomputable section

open NumberField
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {B : Type*} [CommRing B] [Algebra (𝓞 K) B]
  [Module.Finite (𝓞 K) B]

/-- The actual finite-place affine fibre algebra is finite as a
SET, not just a zero-dimensional abstract Artinian algebra.
No independent finite-fibre or residue-field hypothesis. -/
theorem numberFieldVerticalTensor_finite
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finite (B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) := by
  letI : (v.asIdeal).IsMaximal := v.isMaximal
  letI : Finite (𝓞 K ⧸ v.asIdeal) := inferInstance
  letI : Module.Finite (𝓞 K)
      (B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) := inferInstance
  letI : Algebra (𝓞 K ⧸ v.asIdeal)
      (B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) :=
    Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower (𝓞 K) (𝓞 K ⧸ v.asIdeal)
      (B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) :=
    Algebra.TensorProduct.right_isScalarTower
  letI : Module.Finite (𝓞 K ⧸ v.asIdeal)
      (B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) :=
    Module.Finite.of_restrictScalars_finite
      (𝓞 K) (𝓞 K ⧸ v.asIdeal)
      (B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal))
  exact Module.finite_of_finite (𝓞 K ⧸ v.asIdeal)

/-- The honest original quotient B/(v B) is ALSO a finite set;
the equivalence to the genuine tensor fibre is the PINNED
Mathlib algebra equivalence, not a proof hypothesis. -/
theorem numberFieldVerticalExtendedQuotient_finite
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finite (B ⧸ numberFieldVerticalExtendedIdeal (B := B) v) := by
  letI : Finite (B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) :=
    numberFieldVerticalTensor_finite (B := B) v
  let e : (B ⧸ numberFieldVerticalExtendedIdeal (B := B) v) ≃ₐ[B]
      (B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) :=
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot B v.asIdeal
  exact Finite.of_surjective e.symm e.symm.surjective

/-- In particular EVERY ideal quotient of this true finite
affine fibre is a FINITE SET, regardless of whether the ideal
is reduced, maximal, or contains nilpotents. -/
theorem numberFieldVerticalTensor_idealQuotient_finite
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (P : Ideal (B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal))) :
    Finite ((B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) ⧸ P) := by
  letI : Finite (B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) :=
    numberFieldVerticalTensor_finite (B := B) v
  exact Finite.of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective

end ArithCoh.Faltings.Calculus
