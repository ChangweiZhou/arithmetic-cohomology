module

public import RequestProject.DRR.Duality

@[expose] public section

open scoped TensorProduct

namespace ArithCoh.DRR

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {A V : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

/-- Extending forms along a base-change chart is injective. -/
theorem dualChart_injective (j : A →ₗ[R] V) (hV : IsBaseChange K j) :
    Function.Injective (dualChart j hV) := by
  intro f g h
  ext a
  apply IsFractionRing.injective R K
  simpa only [dualChart_apply] using congrArg (fun F : Module.Dual K V => F (j a)) h

/-- The dual-basis reconstruction identity extends to the fraction-field vector space. -/
theorem dualChart_reconstruction (j : A →ₗ[R] V) (hV : IsBaseChange K j)
    {m : ℕ} (x : Fin m → A) (f : Fin m → Module.Dual R A)
    (h : ∀ a, ∑ k, f k a • x k = a) (v : V) :
    ∑ k, dualChart j hV (f k) v • j (x k) = v := by
  classical
  have heq : (∑ k, (dualChart j hV (f k)).smulRight (j (x k))) =
      (LinearMap.id : V →ₗ[K] V) := by
    apply hV.algHom_ext
    intro a
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, dualChart_apply,
      LinearMap.id_apply, algebraMap_smul]
    simpa only [map_sum, map_smul] using congrArg j (h a)
  simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.id_apply]
    using LinearMap.congr_fun heq v

/-- A finite projective module's extended dual forms span the full vector-space dual. -/
theorem dualChart_span_eq_top [Module.Finite R A] [Module.Projective R A]
    (j : A →ₗ[R] V) (hV : IsBaseChange K j) :
    Submodule.span K (LinearMap.range (dualChart j hV) : Set (Module.Dual K V)) = ⊤ := by
  classical
  obtain ⟨m, x, f, h⟩ := exists_dual_family (R := R) A
  rw [eq_top_iff]
  intro g _
  have hg : g = ∑ k, g (j (x k)) • dualChart j hV (f k) := by
    ext v
    have hv := congrArg g (dualChart_reconstruction j hV x f h v)
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, mul_comm] using hv.symm
  rw [hg]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (Submodule.subset_span (LinearMap.mem_range_self _ (f k)))

end ArithCoh.DRR
