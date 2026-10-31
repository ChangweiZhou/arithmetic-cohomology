import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp

/-! # `K ⊗_R M` for an `R`-submodule of a field (worker wF1, row Z15 (iii) on the generic fibre)

`R` a domain with fraction field `K`, `F` a field over `K` (and `R`, compatibly), `M ⊆ F` an
`R`-submodule. Pure algebra, used for `K ⊗_{O_K} H⁰(X, O(D))` inside the function field `K(X)`.
* `frrZ_span_clear`, `frrZ_mem_span_iff`: `y ∈ K·M ↔ ∃ r ≠ 0, r y ∈ M` (clearing denominators);
* `frrZSpanIncl_isLocalizedModule`: `M → K·M` is the localization at `R \ 0`;
* `frrZTensorSpanEquiv : K ⊗[R] M ≃ₗ[K] K·M` (so `finrank_K (K ⊗ M) = finrank_K (K·M)`).
-/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace ArithCoh.Deligne.FRR
variable {R K F : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field F] [Algebra R F] [Algebra K F] [IsScalarTower R K F]

/-- The inclusion `M → K·M` of an `R`-submodule of `F`. -/
def frrZSpanIncl (M : Submodule R F) : M →ₗ[R] Submodule.span K (M : Set F) where
  toFun m := ⟨m.1, Submodule.subset_span m.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsFractionRing R K] in
theorem frrZ_algebraMap_ne_zero_aux (K' : Type) [Field K'] [Algebra R K'] [IsFractionRing R K'] [Algebra K' F]
    [IsScalarTower R K' F] {r : R} (hr : r ≠ 0) : algebraMap R F r ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply R K' F]
  exact (map_ne_zero _).mpr ((IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hr)))

include K in
theorem frrZ_algebraMap_ne_zero {r : R} (hr : r ≠ 0) : algebraMap R F r ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply R K F]
  exact (map_ne_zero _).mpr ((IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hr)))

/-- Every element of `K·M` is `m / r`. -/
theorem frrZ_span_clear (M : Submodule R F) (y : F) (hy : y ∈ Submodule.span K (M : Set F)) :
    ∃ r : R, r ≠ 0 ∧ r • y ∈ M := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rwa [one_smul]⟩
  | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact M.zero_mem⟩
  | add x z _ _ hx hz =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hbz⟩ := hz
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm a b x]
    exact M.add_mem (M.smul_mem b hax) (M.smul_mem a hbz)
  | smul c x _ hx =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨n, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) c
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    refine ⟨s * a, mul_ne_zero hs0 ha, ?_⟩
    have hsK : algebraMap R K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    have : (s * a) • ((algebraMap R K n / algebraMap R K s) • x) = n • (a • x) := by
      simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply R K F, map_mul, map_div₀]
      have hsF : algebraMap K F (algebraMap R K s) ≠ 0 := (map_ne_zero _).mpr hsK
      field_simp
    rw [this]
    exact M.smul_mem _ hax

theorem frrZSpanIncl_isLocalizedModule (M : Submodule R F) :
    IsLocalizedModule (nonZeroDivisors R) (frrZSpanIncl (K := K) M) where
  map_units x := by
    rw [Module.End.isUnit_iff]
    have hx : algebraMap R K x ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors x.2
    constructor
    · intro y z h
      apply Subtype.ext
      have h' := congrArg (fun w : Submodule.span K (M : Set F) => (w : F)) h
      simp only [Module.algebraMap_end_apply, Submodule.coe_smul_of_tower] at h'
      rw [Algebra.smul_def, Algebra.smul_def] at h'
      exact mul_left_cancel₀ (frrZ_algebraMap_ne_zero_aux K (nonZeroDivisors.ne_zero x.2)) h'
    · intro y
      refine ⟨(algebraMap R K x)⁻¹ • y, Subtype.ext ?_⟩
      simp only [Module.algebraMap_end_apply, Submodule.coe_smul_of_tower]
      rw [← algebraMap_smul K (x : R), smul_smul, mul_inv_cancel₀ hx, one_smul]
  surj y := by
    obtain ⟨r, hr, hry⟩ := frrZ_span_clear M y.1 y.2
    exact ⟨(⟨r • y.1, hry⟩, ⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩), Subtype.ext rfl⟩
  exists_of_eq {x₁ x₂} h :=
    ⟨1, by rw [one_smul, one_smul]; exact Subtype.ext (congrArg (fun w : Submodule.span K (M : Set F) => (w : F)) h)⟩

/-- **`K ⊗_R M ≅ K·M`** for an `R`-submodule `M` of a `K`-field `F`. -/
def frrZTensorSpanEquiv (M : Submodule R F) : K ⊗[R] M ≃ₗ[K] Submodule.span K (M : Set F) :=
  haveI := frrZSpanIncl_isLocalizedModule (K := K) M
  (IsLocalizedModule.isBaseChange (nonZeroDivisors R) K (frrZSpanIncl (K := K) M)).equiv

/-- **`y ∈ K·M ↔ ∃ r ≠ 0, r • y ∈ M`.** -/
theorem frrZ_mem_span_iff (M : Submodule R F) (y : F) :
    y ∈ Submodule.span K (M : Set F) ↔ ∃ r : R, r ≠ 0 ∧ r • y ∈ M := by
  refine ⟨frrZ_span_clear M y, fun ⟨r, hr, hry⟩ => ?_⟩
  have hrK : algebraMap R K r ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
  have hy : y = (algebraMap R K r)⁻¹ • (r • y) := by
    rw [← algebraMap_smul K r y, smul_smul, inv_mul_cancel₀ hrK, one_smul]
  rw [hy]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hry)

theorem frrZ_finrank_tensor_eq_span (M : Submodule R F) :
    Module.finrank K (K ⊗[R] M) = Module.finrank K (Submodule.span K (M : Set F)) :=
  (frrZTensorSpanEquiv M).finrank_eq

end ArithCoh.Deligne.FRR
