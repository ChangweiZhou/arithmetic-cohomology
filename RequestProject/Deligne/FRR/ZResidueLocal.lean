import RequestProject.Deligne.FRR.ZResidueTensor
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.Submodule
/-! # The local ring at the `K'`-rational point after base change is a DVR (worker wF1, row Z15 (v))

`O` a DVR and `K`-algebra, `π : O →ₐ[K] K'` onto (residue field `K'`), `K'/K` finite separable.
`P = ker (frrZResφ π) ⊆ O ⊗_K K'` is the `K'`-rational point of `Spec (O ⊗_K K')` over the closed point
(FRR: the point of `X_{K'}` over `x ∈ X_K` given by `κ(x) ⊗_K K' → K'`), `O'' = frrZResLoc π = (O ⊗_K K')_P`.
* `frrZ_y_sub_mem`: `1 ⊗ α − a ∈ t O''` (`α` primitive, `π a = α`, Taylor at `a`, `g'(α) ≠ 0` by separability);
* `frrZ_ker_mem_span`, **`frrZResLoc_maximalIdeal`**: `𝔪(O'') = t O''` for a uniformizer `t` of `O`;
* **`frrZResLoc_isDVR`**: if `O ⊗_K K'` is a domain, `O''` is a DVR (noetherian local domain with principal
  nonzero maximal ideal; Mathlib's `IsDiscreteValuationRing.TFAE`);
* **`frrZResLoc_residue`**: residue field `K'`: every `x ∈ O''` is `≡ 1 ⊗ c` mod `𝔪(O'')` for some `c ∈ K'`.
No smoothness is used: regularity of `O''` comes from `O` being a DVR and `K'/K` separable.
-/
noncomputable section
set_option autoImplicit false
open Polynomial IsLocalRing
open scoped TensorProduct
namespace ArithCoh.Deligne.FRR
variable {K O K' : Type*} [Field K] [CommRing O] [Algebra K O] [Field K'] [Algebra K K']
variable (π : O →ₐ[K] K')

/-- The kernel of `frrZResφ`, the `K'`-rational point of `Spec (O ⊗_K K')`. -/
abbrev frrZResP : Ideal (O ⊗[K] K') := RingHom.ker (frrZResφ π).toRingHom

instance frrZResP_isPrime : (frrZResP π).IsPrime := RingHom.ker_isPrime _

theorem frrZ_ker_eq_maximal [IsLocalRing O] (hπ : Function.Surjective π) :
    RingHom.ker π.toRingHom = maximalIdeal O :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π.toRingHom hπ)

/-- The local ring of `X_{K'}` at the `K'`-rational point over the closed point of `O`. -/
abbrev frrZResLoc := Localization.AtPrime (frrZResP π)

variable {π}

/-- **`y − a ∈ t·O''`**: `1 ⊗ α − a` lies in `t O''` (`α` primitive, `π a = α`, `g = minpoly α` separable). -/
theorem frrZ_y_sub_mem [IsLocalRing O] (hπ : Function.Surjective π) (t : O)
    (ht : maximalIdeal O = Ideal.span {t}) (α : K') (hsep : (minpoly K α).Separable) (a : O)
    (ha : π a = α) :
    algebraMap _ (frrZResLoc π) ((1 : O) ⊗ₜ[K] α - algebraMap O (O ⊗[K] K') a) ∈
      Ideal.span {algebraMap _ (frrZResLoc π) (algebraMap O (O ⊗[K] K') t)} := by
  set y : O ⊗[K] K' := (1 : O) ⊗ₜ[K] α
  have hy : aeval y (minpoly K α) = 0 := by
    have : aeval y (minpoly K α) =
        (Algebra.TensorProduct.includeRight : K' →ₐ[K] O ⊗[K] K') (aeval α (minpoly K α)) := by
      rw [← aeval_algHom_apply]; rfl
    rw [this, minpoly.aeval, map_zero]
  obtain ⟨k, hk⟩ := frrZ_taylor (minpoly K α) a y hy
  set u := algebraMap O (O ⊗[K] K') (aeval a (derivative (minpoly K α))) + k * (y - algebraMap O _ a)
  have hφya : frrZResφ π (y - algebraMap O _ a) = 0 := by
    rw [map_sub, frrZResφ_right, frrZResφ_left, ha, sub_self]
  have hu : u ∉ frrZResP π := by
    intro h
    have h' : frrZResφ π u = 0 := h
    rw [map_add, map_mul, hφya, mul_zero, add_zero, frrZResφ_left, ← aeval_algHom_apply, ha] at h'
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval K α) h'
  have hg : aeval a (minpoly K α) ∈ Ideal.span {t} := by
    rw [← ht, ← frrZ_ker_eq_maximal π hπ]
    change π (aeval a (minpoly K α)) = 0
    rw [← aeval_algHom_apply, ha, minpoly.aeval]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hg
  have hU : IsUnit (algebraMap _ (frrZResLoc π) u) :=
    IsLocalization.map_units (frrZResLoc π) (⟨u, hu⟩ : (frrZResP π).primeCompl)
  rw [Ideal.mem_span_singleton']
  refine ⟨-(algebraMap _ (frrZResLoc π) (algebraMap O (O ⊗[K] K') s)) * ↑hU.unit⁻¹, ?_⟩
  have e := congrArg (algebraMap _ (frrZResLoc π)) hk
  rw [map_mul, map_neg, ← hs, map_mul, map_mul] at e
  have hY : algebraMap _ (frrZResLoc π) (y - algebraMap O _ a) =
      -(algebraMap _ (frrZResLoc π) (algebraMap O (O ⊗[K] K') s) *
        algebraMap _ (frrZResLoc π) (algebraMap O (O ⊗[K] K') t)) * ↑hU.unit⁻¹ := by
    rw [← e, mul_assoc, IsUnit.mul_val_inv, mul_one]
  rw [hY]; ring

theorem frrZResφ_y_sub {α : K'} {a : O} (ha : π a = α) :
    frrZResφ π ((1 : O) ⊗ₜ[K] α - algebraMap O (O ⊗[K] K') a) = 0 := by
  rw [map_sub, frrZResφ_right, frrZResφ_left, ha, sub_self]

/-- **`P·O'' ⊆ t O''`**: every element of the kernel of `frrZResφ` lies in `t O''`. -/
theorem frrZ_ker_mem_span [IsLocalRing O] (hπ : Function.Surjective π) (t : O)
    (ht : maximalIdeal O = Ideal.span {t}) (α : K') (hα : Algebra.adjoin K {α} = ⊤)
    (hsep : (minpoly K α).Separable) (r : O ⊗[K] K') (hr : r ∈ frrZResP π) :
    algebraMap _ (frrZResLoc π) r ∈
      Ideal.span {algebraMap _ (frrZResLoc π) (algebraMap O (O ⊗[K] K') t)} := by
  obtain ⟨a, ha⟩ := hπ α
  obtain ⟨p, rfl⟩ := frrZ_tensor_eq_aeval α hα r
  obtain ⟨q, hq⟩ := frrZ_eval_sub p a ((1 : O) ⊗ₜ[K] α)
  have hpa : aeval a p ∈ Ideal.span {t} := by
    rw [← ht, ← frrZ_ker_eq_maximal π hπ]
    have h' : frrZResφ π (aeval ((1 : O) ⊗ₜ[K] α) p) = 0 := hr
    rw [hq, map_add, map_mul, frrZResφ_y_sub ha, zero_mul, add_zero, frrZResφ_left] at h'
    exact h'
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hpa
  rw [hq, map_add, map_mul]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ (frrZ_y_sub_mem hπ t ht α hsep a ha))
  rw [← hs, map_mul, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- **The maximal ideal of `O''` is `t O''`.** -/
theorem frrZResLoc_maximalIdeal [IsLocalRing O] (hπ : Function.Surjective π) (t : O)
    (ht : maximalIdeal O = Ideal.span {t}) (α : K') (hα : Algebra.adjoin K {α} = ⊤)
    (hsep : (minpoly K α).Separable) :
    maximalIdeal (frrZResLoc π) =
      Ideal.span {algebraMap _ (frrZResLoc π) (algebraMap O (O ⊗[K] K') t)} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    exact fun r hr => frrZ_ker_mem_span hπ t ht α hα hsep r hr
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    apply Ideal.mem_map_of_mem
    show frrZResφ π (algebraMap O _ t) = 0
    rw [frrZResφ_left]
    have : t ∈ RingHom.ker π.toRingHom := by
      rw [frrZ_ker_eq_maximal π hπ, ht]; exact Ideal.mem_span_singleton_self t
    exact this

theorem frrZResLoc_noetherian [IsDomain O] [IsDiscreteValuationRing O] [FiniteDimensional K K'] :
    IsNoetherianRing (frrZResLoc π) :=
  IsLocalization.isNoetherianRing (frrZResP π).primeCompl _ (IsNoetherianRing.of_finite O _)

/-- **`O'' = (O ⊗_K K')_P` is a DVR** (`O ⊗_K K'` a domain, `K'/K` finite separable, `π` onto). -/
theorem frrZResLoc_isDVR [IsDomain O] [IsDiscreteValuationRing O] [FiniteDimensional K K']
    [Algebra.IsSeparable K K'] [IsDomain (O ⊗[K] K')] (hπ : Function.Surjective π) :
    IsDiscreteValuationRing (frrZResLoc π) := by
  haveI := frrZResLoc_noetherian (π := π)
  obtain ⟨t, htirr⟩ := IsDiscreteValuationRing.exists_irreducible O
  have ht := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp htirr
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K K'
  have hα' : Algebra.adjoin K {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α),
      hα, IntermediateField.top_toSubalgebra]
  have hsep : (minpoly K α).Separable := Algebra.IsSeparable.isSeparable K α
  have hM := frrZResLoc_maximalIdeal hπ t ht α hα' hsep
  have hT : algebraMap _ (frrZResLoc π) (algebraMap O (O ⊗[K] K') t) ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (O ⊗[K] K') (frrZResLoc π)),
      (IsLocalization.injective (frrZResLoc π) (frrZResP π).primeCompl_le_nonZeroDivisors).eq_iff,
      ← map_zero (algebraMap O (O ⊗[K] K'))]
    intro h
    exact htirr.ne_zero (Algebra.TensorProduct.includeLeft_injective (S := O)
      (algebraMap K K').injective h)
  have hnf : ¬IsField (frrZResLoc π) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hM, Ideal.span_singleton_eq_bot]; exact hT
  have hP : (maximalIdeal (frrZResLoc π)).IsPrincipal := ⟨⟨_, hM⟩⟩
  exact ((IsDiscreteValuationRing.TFAE (frrZResLoc π) hnf).out 0 4).mpr hP

/-- The constants `K' → O''`, `c ↦ 1 ⊗ c`. -/
abbrev frrZResConst : K' →+* frrZResLoc π :=
  (algebraMap (O ⊗[K] K') (frrZResLoc π)).comp
    (Algebra.TensorProduct.includeRight : K' →ₐ[K] O ⊗[K] K').toRingHom

/-- **Residue field `K'`**: every element of `O''` is a constant modulo the maximal ideal. -/
theorem frrZResLoc_residue (x : frrZResLoc π) :
    ∃ c : K', x - frrZResConst c ∈ maximalIdeal (frrZResLoc π) := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (frrZResP π).primeCompl x
  have hs : frrZResφ π (s : O ⊗[K] K') ≠ 0 := s.2
  refine ⟨frrZResφ π r / frrZResφ π s, ?_⟩
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  have hmem : r - (1 : O) ⊗ₜ[K] (frrZResφ π r / frrZResφ π s) * s ∈ frrZResP π := by
    show frrZResφ π _ = 0
    rw [map_sub, map_mul, frrZResφ_right, div_mul_cancel₀ _ hs, sub_self]
  have he : IsLocalization.mk' (frrZResLoc π) r s - frrZResConst (frrZResφ π r / frrZResφ π s) =
      algebraMap _ _ (r - (1 : O) ⊗ₜ[K] (frrZResφ π r / frrZResφ π s) * s) *
        IsLocalization.mk' (frrZResLoc π) (1 : O ⊗[K] K') s := by
    rw [map_sub, sub_mul, ← IsLocalization.mk'_eq_mul_mk'_one, map_mul, mul_assoc,
      ← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.mk'_self', mul_one]
    rfl
  rw [he]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hmem)

end ArithCoh.Deligne.FRR
