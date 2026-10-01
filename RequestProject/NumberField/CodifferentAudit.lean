module

public import Mathlib

/-!
# Round 4B, part II: capability audit of Mathlib's number-field APIs

Every declaration listed here is type-checked against the pinned Mathlib.  The ones marked
**used** are used in `RequestProject/NumberField/Codifferent.lean`.

| Topic | Mathlib declaration | used |
|---|---|---|
| number fields | `NumberField` | yes |
| ring of integers | `NumberField.RingOfIntegers` (`𝓞 K`) | yes |
| finiteness / freeness over ℤ | `Module.Finite ℤ (𝓞 K)`, `Module.Free ℤ (𝓞 K)` instances | yes |
| integral basis | `NumberField.RingOfIntegers.basis`, `NumberField.integralBasis`, `integralBasis_apply` | yes (surjectivity proof only) |
| field trace | `Algebra.trace` | yes |
| trace form, nondegeneracy | `Algebra.traceForm`, `traceForm_nondegenerate` | yes |
| dual basis of a nondegenerate form | `LinearMap.BilinForm.dualBasis`, `apply_dualBasis_left` | yes |
| integral trace | `Algebra.intTrace`, `Algebra.algebraMap_intTrace` | yes |
| trace dual | `Submodule.traceDual`, `Submodule.mem_traceDual` | (via `FractionalIdeal.dual`) |
| codifferent | `FractionalIdeal.dual`, `FractionalIdeal.mem_dual`, `FractionalIdeal.dual_ne_zero` | yes |
| different | `differentIdeal`, `coeIdeal_differentIdeal` | audit only |
| fractional ideals | `FractionalIdeal`, `FractionalIdeal.mem_one_iff`, `FractionalIdeal.coeSubmoduleHom` | yes |
| inverse fractional ideals | `FractionalIdeal` is a `GroupWithZero` over a Dedekind domain (`isUnit_iff_ne_zero`) | yes |
| Dedekind structure | `IsDedekindDomain (𝓞 K)` instance | yes |
| invertible submodules are projective | `Submodule.projective_of_isUnit` | audit only |
| invertible modules | `Module.Invertible`, `Module.Invertible.congr` + instances `Module.Finite`, `Module.Projective` | yes |
| rank one | `Module.Invertible.finrank_eq_one`, `IsLocalizedModule.rank_eq`, `IsLocalization.rank_eq` | yes |
| localization / base change | `isLocalizedModule_iff_isBaseChange`, `TensorProduct.isBaseChange` | yes |
| finite presentation | `Module.finitePresentation_of_projective` | yes |
| dual bases for f.g. projective modules | `Module.projective_lifting_property`, `Module.Finite.exists_fin'` | (Round 4A) |

**Not found in Mathlib:** a ready-made `𝓞 K`-linear equivalence between `FractionalIdeal.dual ℤ ℚ 1`
and `Module.Dual ℤ (𝓞 K)`; it is constructed in this round (`codifferentEquivZDual`).
-/

@[expose] public section

noncomputable section

open NumberField nonZeroDivisors

namespace ArithCoh.NFAudit

variable (K : Type*) [Field K] [NumberField K]

example : CommRing (𝓞 K) := inferInstance
example : Module.Finite ℤ (𝓞 K) := inferInstance
example : Module.Free ℤ (𝓞 K) := inferInstance
example : IsDedekindDomain (𝓞 K) := inferInstance
example : IsFractionRing (𝓞 K) K := inferInstance
example : IsIntegralClosure (𝓞 K) ℤ K := inferInstance

#check @NumberField.RingOfIntegers.basis
#check @NumberField.integralBasis
#check @NumberField.integralBasis_apply
#check @Algebra.trace
#check @Algebra.traceForm
#check @traceForm_nondegenerate
#check @LinearMap.BilinForm.dualBasis
#check @LinearMap.BilinForm.apply_dualBasis_left
#check @Algebra.intTrace
#check @Algebra.algebraMap_intTrace
#check @Submodule.traceDual
#check @Submodule.mem_traceDual
#check @FractionalIdeal.dual
#check @FractionalIdeal.mem_dual
#check @FractionalIdeal.dual_ne_zero
#check @differentIdeal
#check @FractionalIdeal.mem_one_iff
#check @FractionalIdeal.coeSubmoduleHom
#check @Submodule.projective_of_isUnit
#check @Module.Invertible
#check @Module.Invertible.congr
#check @Module.Invertible.finrank_eq_one
#check @IsLocalizedModule.rank_eq
#check @IsLocalization.rank_eq
#check @isLocalizedModule_iff_isBaseChange
#check @Module.finitePresentation_of_projective
#check @Module.projective_lifting_property

/-- The codifferent as a fractional ideal of `𝓞 K`. -/
example : FractionalIdeal (𝓞 K)⁰ K := FractionalIdeal.dual ℤ ℚ 1

/-- Nonzero fractional ideals of `𝓞 K` are units. -/
example (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) : IsUnit I := isUnit_iff_ne_zero.mpr hI

/-- Invertible modules are finite and projective. -/
example (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    Module.Finite R M ∧ Module.Projective R M := ⟨inferInstance, inferInstance⟩

end ArithCoh.NFAudit
