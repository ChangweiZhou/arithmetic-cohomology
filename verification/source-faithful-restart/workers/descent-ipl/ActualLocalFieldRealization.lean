import ActualPAdicGaloisFrobenioid
import Iut.Concrete.LocalConstruct.Packet
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FieldSimp

/-!
# Realizing the actual selected completion in the genuine local Frobenioid

IUT III Remark 3.9.5(vii)(Ob2)-(Ob3) uses the selected holomorphic local
field, and (ix)(cQ3) realizes its determinant in the corresponding local
Frobenioid. This file embeds the actual number-field completion into the
fixed p-adic algebraic closure and retains an algebra equivalence with its
image. It never silently identifies its residue-cardinality norm with the
spectral norm on the closure. The spectral norm and its rational valuation
are computed from the actual minimal polynomial.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualLocalFieldRealization

open NumberField Iut.LocalConstruct Iut.Frobenioid

variable (p : ℕ) [hp : Fact p.Prime]

/-- The spectral valuation of EVERY actual algebraic p-adic element is
rational. Thus passing to gammaQ does not discard rational functions. -/
theorem ord_mem_gammaQ (x : (PadicAlgCl p)ˣ) :
    PAdicGalois.ord p (Additive.ofMul x) ∈ PAdicGalois.gammaQ := by
  let f := minpoly ℚ_[p] (x : PadicAlgCl p)
  have hx : IsIntegral ℚ_[p] (x : PadicAlgCl p) := Algebra.IsIntegral.isIntegral _
  have hf0 : f.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hx x.ne_zero
  have hn : ‖(x : PadicAlgCl p)‖ =
      (p : ℝ) ^ ((-(f.coeff 0).valuation : ℝ) / f.natDegree) := by
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow]
    change ‖f.coeff 0‖ ^ (1 / (f.natDegree : ℝ)) = _
    rw [Padic.norm_eq_zpow_neg_valuation hf0, ← Real.rpow_intCast,
      ← Real.rpow_mul (by exact_mod_cast hp.out.pos.le)]
    congr 1
    push_cast
    ring
  change PAdicGalois.ord p (Additive.ofMul x) ∈
    (algebraMap ℚ ℝ).toAddMonoidHom.range
  refine ⟨(f.coeff 0).valuation / (f.natDegree : ℚ), ?_⟩
  change (algebraMap ℚ ℝ) (((f.coeff 0).valuation : ℚ) / (f.natDegree : ℚ)) =
    -Real.logb (p : ℝ) ‖(x : PadicAlgCl p)‖
  rw [map_div₀, map_intCast, map_natCast]
  rw [hn, Real.logb_rpow (by exact_mod_cast hp.out.pos)
    (by exact_mod_cast hp.out.ne_one)]
  ring

section Completion

universe u
variable {F : Type u} [Field F] [NumberField F]
variable (prime : Nat.Primes) (w : FinitePlace F)
variable [hw : Fact (residueChar w = prime)]

noncomputable local instance : Algebra ℚ_[prime] (completionAt F w) := padicAlgebra hw.out
local instance : Module.Finite ℚ_[prime] (completionAt F w) := finite_padicAlgebra hw.out

/-- Actual algebraic embedding of the chosen number-field completion. -/
def completionEmbedding : completionAt F w →ₐ[ℚ_[prime]] PadicAlgCl prime :=
  IsAlgClosed.lift (R := ℚ_[prime]) (S := completionAt F w) (M := PadicAlgCl prime)

/-- The local field supplied to the actual Galois Frobenioid. -/
def completionImage : IntermediateField ℚ_[prime] (PadicAlgCl prime) :=
  (completionEmbedding prime w).fieldRange

/-- Retain the isomorphism from the original completion, not just its name
or the fact that some local field exists. -/
def completionImageEquiv : completionAt F w ≃ₐ[ℚ_[prime]] completionImage prime w :=
  (completionEmbedding prime w).equivFieldRange

theorem completionImage_finite : FiniteDimensional ℚ_[prime] (completionImage prime w) :=
  Module.Finite.of_surjective (completionImageEquiv prime w).toLinearMap
    (completionImageEquiv prime w).surjective

theorem completionEmbedding_injective : Function.Injective (completionEmbedding prime w) :=
  (completionEmbedding prime w).injective

/-- Correct norm statement: this is the spectral norm over Q_p. No false
isometry with the original residue-cardinality norm is asserted. -/
theorem completionEmbedding_norm (x : completionAt F w) :
    ‖completionEmbedding prime w x‖ = spectralNorm ℚ_[prime] (completionAt F w) x := by
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    minpoly.algHom_eq (completionEmbedding prime w) (completionEmbedding_injective prime w)]

end Completion
end Iut.SourceFaithful.ActualLocalFieldRealization
