import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.HopkinsLevitzki

/-! SOURCE ONLY / UNCOMPILED. Exact NormMultiplicative prefix from published
revision a8f71b5545c7975e45b1aeb5a56b89e482e61e94, blob
c692162616852b619fb70a0f65e4847701b1eb7e. Only imports and this boundary comment
are changed; the two declarations and their proofs are verbatim. This avoids
an unrelated determinant-class import chain. Central compiler owner only. -/

noncomputable section

open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

universe u

/-- A finite algebra over a Noetherian ring is a Noetherian ring. -/
theorem isNoetherianRing_of_finite (R : Type u) [CommRing R] [IsNoetherianRing R] (B : Type u)
    [CommRing B] [Algebra R B] [Module.Finite R B] : IsNoetherianRing B :=
  isNoetherian_of_tower R inferInstance

variable {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  {B : Type u} [CommRing B] [Algebra R B] [Module.Finite R B]

include R in
/-- **An invertible module is an ideal meeting `R`.** Every invertible `B`-module is isomorphic to
an ideal `J ⊆ B` containing the image of some nonzero `r ∈ R`. -/
theorem exists_ideal_of_invertible (Q : Type u) [AddCommGroup Q] [Module B Q]
    [Module.Invertible B Q] :
    ∃ (J : Ideal B) (r : R), r ≠ 0 ∧ algebraMap R B r ∈ J ∧ Nonempty (Q ≃ₗ[B] J) := by
  haveI : IsNoetherianRing B := isNoetherianRing_of_finite R B
  obtain ⟨J, ⟨e⟩⟩ := Module.Invertible.exists_linearEquiv_ideal B Q
  haveI : Module.Invertible B J := Module.Invertible.congr e
  obtain ⟨x, hxJ, hx⟩ := Ideal.nonempty_inter_nonZeroDivisors_of_faithfulSMul (I := J)
  obtain ⟨p, hpmonic, hp⟩ := Algebra.IsIntegral.isIntegral (R := R) x
  obtain ⟨i, hi, hmem⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_non_zero_divisor_root_mem
    (f := algebraMap R B) (I := J) (fun {y} hy => (mem_nonZeroDivisors_iff.mp hx).2 y hy) hxJ
    hpmonic.ne_zero hp
  exact ⟨J, p.coeff i, hi, hmem, ⟨e⟩⟩


end ArithCoh.DRR.Divisor

