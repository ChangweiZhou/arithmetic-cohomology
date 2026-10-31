import RequestProject.Deligne.FRR.R08Covolume
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # R08 (X01 core): coordinates of an `O_K`-module (FRR's `originalHRMixedMap`) (worker wF2)

For an `O_K`-module `H` and a `K`-basis `b` of `K ⊗ H`:
* `frrR08CoordMap b : H → (K ⊗ ℝ)^n`: FRR's `originalHRMixedMap` with `originalHRBasis` replaced by `b`
  (same term); `frrR08Coord b : H → K^n`, `frrR08CoordImage b` its image `≅ H/H_tors`.
* `frrR08CoordMap_range`: `range (frrR08CoordMap b) = frrR08Lattice (frrR08CoordImage b)`;
  `frrR08CoordImage_span`: the image spans `K^n` (`K ⊗ H` is the localization).
* Torsion `H`: `K ⊗ H = 0` (`frrR08_tensor_subsingleton_of_isTorsion`), `n = 0`,
  `#H_tors = #H`; in rank `0` the covolume is `1` (`frrR08_covolume_rank_zero`).
-/
noncomputable section
open NumberField MeasureTheory Module
open scoped BigOperators Matrix nonZeroDivisors Classical TensorProduct

namespace ArithCoh.Deligne.FRR

variable {K : Type*} [Field K] [NumberField K]
  {H : Type*} [AddCommGroup H] [Module (𝓞 K) H] {n : ℕ}

/-- FRR's `originalHRMixedMap` for an arbitrary `O_K`-module `H` and `K`-basis `b` of `K ⊗ H`
(the same term, with `originalHRBasis` replaced by `b`). -/
def frrR08CoordMap (b : Basis (Fin n) K (K ⊗[𝓞 K] H)) : H →ₗ[ℤ] frrR08MixedPi K n :=
  LinearMap.pi fun i =>
    (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
      ((((Finsupp.lapply i).comp b.repr.toLinearMap).restrictScalars ℤ).comp
        ((TensorProduct.mk (𝓞 K) K H 1).restrictScalars ℤ))

/-- The `O_K`-linear coordinates `H → K ⊗ H ≅ K^n`. -/
def frrR08Coord (b : Basis (Fin n) K (K ⊗[𝓞 K] H)) : H →ₗ[𝓞 K] (Fin n → K) :=
  ((Finsupp.linearEquivFunOnFinite K K (Fin n)).toLinearMap ∘ₗ b.repr.toLinearMap).restrictScalars
    (𝓞 K) ∘ₗ TensorProduct.mk (𝓞 K) K H 1

/-- The image `H/H_tors ≅ M ⊂ K^n` of `H` in coordinates. -/
abbrev frrR08CoordImage (b : Basis (Fin n) K (K ⊗[𝓞 K] H)) : Submodule (𝓞 K) (Fin n → K) :=
  LinearMap.range (frrR08Coord b)

theorem frrR08CoordMap_range (b : Basis (Fin n) K (K ⊗[𝓞 K] H)) :
    LinearMap.range (frrR08CoordMap b) = frrR08Lattice (frrR08CoordImage b) := by
  ext y
  simp only [LinearMap.mem_range, frrR08Lattice, Submodule.mem_map, Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, ⟨h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩

instance frrR08CoordImage_finite [Module.Finite (𝓞 K) H] (b : Basis (Fin n) K (K ⊗[𝓞 K] H)) :
    Module.Finite (𝓞 K) (frrR08CoordImage b) :=
  Module.Finite.range _

theorem frrR08CoordImage_span (b : Basis (Fin n) K (K ⊗[𝓞 K] H)) :
    Submodule.span K (frrR08CoordImage b : Set (Fin n → K)) = ⊤ := by
  rw [eq_top_iff]
  rintro v -
  have hb : IsLocalizedModule (𝓞 K)⁰ (TensorProduct.mk (𝓞 K) K H 1) :=
    (isLocalizedModule_iff_isBaseChange (𝓞 K)⁰ K _).mpr (TensorProduct.isBaseChange (𝓞 K) H K)
  obtain ⟨⟨h, s⟩, hs⟩ := IsLocalizedModule.surj (𝓞 K)⁰ (TensorProduct.mk (𝓞 K) K H 1)
    (b.repr.symm ((Finsupp.linearEquivFunOnFinite K K (Fin n)).symm v))
  have hsK : algebraMap (𝓞 K) K (s : 𝓞 K) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
  have hv : v = (algebraMap (𝓞 K) K (s : 𝓞 K))⁻¹ • frrR08Coord b h := by
    have h1 := congrArg (fun t => (Finsupp.linearEquivFunOnFinite K K (Fin n)) (b.repr t)) hs
    simp only [Submonoid.smul_def] at h1
    rw [algebra_compatible_smul K (s : 𝓞 K), LinearEquiv.map_smul, LinearEquiv.map_smul,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1
    rw [frrR08Coord, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← h1, smul_smul, inv_mul_cancel₀ hsK, one_smul]
  rw [hv]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

/-- `K ⊗ H = 0` for a torsion `O_K`-module `H`. -/
theorem frrR08_tensor_subsingleton_of_isTorsion (hT : Module.IsTorsion (𝓞 K) H) :
    Subsingleton (K ⊗[𝓞 K] H) := by
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ t : K ⊗[𝓞 K] H, t = 0 by rw [h x, h y]
  intro t
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul k h =>
    obtain ⟨a, ha⟩ := hT (x := h)
    have haK : algebraMap (𝓞 K) K (a : 𝓞 K) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2
    have h0 : (algebraMap (𝓞 K) K (a : 𝓞 K)) ⊗ₜ[𝓞 K] h = 0 := by
      rw [← mul_one (algebraMap (𝓞 K) K (a : 𝓞 K)), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Submonoid.smul_def] at *
      rw [ha, TensorProduct.tmul_zero]
    have : k ⊗ₜ[𝓞 K] h = (k * (algebraMap (𝓞 K) K (a : 𝓞 K))⁻¹) •
        ((algebraMap (𝓞 K) K (a : 𝓞 K)) ⊗ₜ[𝓞 K] h) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_assoc, inv_mul_cancel₀ haK, mul_one]
    rw [this, h0, smul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

theorem frrR08_rank_eq_zero_of_isTorsion (b : Basis (Fin n) K (K ⊗[𝓞 K] H))
    (hT : Module.IsTorsion (𝓞 K) H) : n = 0 := by
  haveI := frrR08_tensor_subsingleton_of_isTorsion hT
  have := Module.finrank_eq_card_basis b
  rw [Module.finrank_zero_of_subsingleton, Fintype.card_fin] at this
  exact this.symm

omit [NumberField K] in
theorem frrR08_card_torsion_of_isTorsion (hT : Module.IsTorsion (𝓞 K) H) :
    Nat.card (Submodule.torsion (𝓞 K) H) = Nat.card H := by
  exact Nat.card_congr
    { toFun := fun x => x.1
      invFun := fun h => ⟨h, (Submodule.mem_torsion_iff h).mpr (hT (x := h))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance frrR08RefHaar_isAddHaar (m : ℕ) : Measure.IsAddHaarMeasure (frrR08RefHaar K m) :=
  Measure.IsAddHaarMeasure.smul _ (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    ENNReal.ofReal_ne_top

/-- In rank zero the covolume is `1`. -/
theorem frrR08_covolume_rank_zero (L : Submodule ℤ (frrR08MixedPi K 0)) :
    ZLattice.covolume L (frrR08RefHaar K 0) = 1 := by
  haveI : DiscreteTopology L := inferInstance
  haveI : IsZLattice ℝ L := ⟨Subsingleton.elim _ _⟩
  have hF : IsAddFundamentalDomain L (Set.univ : Set (frrR08MixedPi K 0)) (frrR08RefHaar K 0) :=
    IsAddFundamentalDomain.mk' MeasurableSet.univ.nullMeasurableSet fun x =>
      ⟨0, Set.mem_univ _, fun y _ => Subsingleton.elim _ _⟩
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L _ hF, frrR08RefHaar, mul_zero, pow_zero,
    ENNReal.ofReal_one, one_smul, measureReal_def, volume_pi, Measure.pi_univ]
  simp

end ArithCoh.Deligne.FRR
