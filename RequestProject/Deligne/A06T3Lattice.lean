import Mathlib

/-!
# A06 T3a: lattice algebra for target 3 (pure commutative algebra over a domain)

* `dual_isTorsionFree`: `Hom_R(N, R)` is torsion-free over a domain `R`.
* `isTorsionFree_of_equiv_dual`: anything isomorphic to a dual is torsion-free (the torsion-free
  half of target 3 follows from the isomorphism half).
* `dualEquivOfEquivSelf`: `N ≃ R` gives `Hom_R(N, R) ≃ R`.
* `bijective_of_surjective_of_finrank_eq_one`: `M` finite torsion-free with `finrank_R M = 1`; a
  surjective `t : M → R` is bijective.
* `surjective_iff_forall_maximal`: `t : M → R` is surjective iff for every maximal ideal `v` some
  `t m ∉ v` (surjectivity of the trace is a fibrewise statement).
* `finrank_tensor_eq`: `finrank_T (T ⊗[R] M) = finrank_R M` for an injective `R → T` into a domain
  (e.g. `𝓞_K → ℂ` through `σ`): the rank input can be read on `ℂ ⊗ H¹(X, ω) = H¹(X_σ, ω)`.
-/

noncomputable section
open scoped TensorProduct
namespace ArithCoh.Deligne.A06.T3

variable {R : Type*} [CommRing R] [IsDomain R]

theorem dual_isTorsionFree (N : Type*) [AddCommGroup N] [Module R N] :
    Module.IsTorsionFree R (Module.Dual R N) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro r φ h
  by_cases hr : r = 0
  · exact Or.inl hr
  refine Or.inr (LinearMap.ext fun n => ?_)
  have := LinearMap.congr_fun h n
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at this
  simpa using (mul_eq_zero.mp this).resolve_left hr

theorem isTorsionFree_of_equiv_dual {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] Module.Dual R N) : Module.IsTorsionFree R M := by
  haveI := dual_isTorsionFree (R := R) N
  exact e.injective.moduleIsTorsionFree _ (fun r m => e.map_smul r m)

/-- `N ≃ R` gives `Hom_R(N, R) ≃ R`. -/
def dualEquivOfEquivSelf {N : Type*} [AddCommGroup N] [Module R N] (e : N ≃ₗ[R] R) :
    Module.Dual R N ≃ₗ[R] R :=
  (e.dualMap.symm).trans (LinearMap.ringLmapEquivSelf R R R)

theorem bijective_of_surjective_of_finrank_eq_one {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] (h1 : Module.finrank R M = 1)
    (t : M →ₗ[R] R) (ht : Function.Surjective t) : Function.Bijective t := by
  refine ⟨?_, ht⟩
  obtain ⟨m, hm⟩ := ht 1
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hli : LinearIndependent R ![x, m] := by
    rw [LinearIndependent.pair_iff]
    intro s u hsu
    have hu : u = 0 := by
      have := congrArg t hsu
      simpa [hx, hm] using this
    subst hu
    simp only [zero_smul, add_zero] at hsu
    exact ⟨(smul_eq_zero.mp hsu).resolve_right hx0, rfl⟩
  have := hli.fintype_card_le_finrank
  simp [h1] at this

omit [IsDomain R] in
theorem surjective_iff_forall_maximal {M : Type*} [AddCommGroup M] [Module R M] (t : M →ₗ[R] R) :
    Function.Surjective t ↔ ∀ v : Ideal R, v.IsMaximal → ∃ m, t m ∉ v := by
  constructor
  · intro ht v hv
    obtain ⟨m, hm⟩ := ht 1
    exact ⟨m, by rw [hm]; exact (Ideal.ne_top_iff_one v).mp hv.ne_top⟩
  · intro h
    let I : Ideal R := LinearMap.range t
    have hI : I = ⊤ := by
      by_contra hne
      obtain ⟨v, hv, hIv⟩ := Ideal.exists_le_maximal I hne
      obtain ⟨m, hm⟩ := h v hv
      exact hm (hIv ⟨m, rfl⟩)
    intro r
    have : r ∈ I := hI ▸ Submodule.mem_top
    obtain ⟨m, hm⟩ := this
    exact ⟨m, hm⟩

omit [IsDomain R] in
theorem finrank_tensor_eq {T : Type*} [CommRing T] [IsDomain T] [Algebra R T]
    (hinj : Function.Injective (algebraMap R T)) (M : Type*) [AddCommGroup M] [Module R M] :
    Module.finrank T (T ⊗[R] M) = Module.finrank R M := by
  haveI : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr hinj
  exact (TensorProduct.isBaseChange R M T).finrank_eq

end ArithCoh.Deligne.A06.T3
