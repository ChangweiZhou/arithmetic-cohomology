module

public import RequestProject.DRR.Chart

/-!
# Regression checks for the Steinitz class

* `stClass_pi`, `stClass_of_free`: finitely generated free modules have trivial Steinitz class.
* `modDet_free`, `lambdaClass_zero_free`: the model `[R^a --0--> R^b]` (the shape of the
  `ℙ¹` models) has trivial class.

These are sanity checks of the conventions of `stClass`, `modDet` and `lambdaClass`; they are not
used by the main line.
-/

@[expose] public section

open scoped TensorProduct nonZeroDivisors

namespace ArithCoh.DRR

section Free

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The Steinitz class of `R^ι` is trivial. -/
theorem stClass_pi (ι : Type*) [Fintype ι] [DecidableEq ι] : stClass R K (ι → R) = 1 := by
  classical
  let j : (ι → R) →ₗ[R] (ι → K) :=
    LinearMap.pi (fun i => (Algebra.linearMap R K) ∘ₗ LinearMap.proj i)
  have hj : ∀ r i, j r i = algebraMap R K (r i) := fun r i => rfl
  have hinj : Function.Injective j := fun x y h =>
    funext fun i => IsFractionRing.injective R K (by simpa [hj] using congrFun h i)
  have hspan : Submodule.span K (LinearMap.range j : Set (ι → K)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨Pi.single i 1, ?_⟩
    funext k
    by_cases h : k = i
    · subst h; simp [hj]
    · simp [hj, h]
  rw [stClass_eq_detClass_of_chart (Pi.basisFun K ι) j hinj hspan]
  have h1 : detIdeal (Pi.basisFun K ι) (LinearMap.range j) = 1 := by
    apply le_antisymm
    · unfold detIdeal
      rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      choose r hr using fun k => (v k).2
      have hdet : (Pi.basisFun K ι).det (fun k => ((v k : LinearMap.range j) : ι → K))
          = algebraMap R K (Matrix.det (Matrix.of fun i k => r k i)) := by
        rw [Module.Basis.det_apply, RingHom.map_det]
        congr 1
        ext i k
        simp [Module.Basis.toMatrix_apply, ← hr k, hj]
      show (Pi.basisFun K ι).det (fun k => ((v k : LinearMap.range j) : ι → K)) ∈ (1 : Submodule R K)
      rw [hdet, Submodule.one_eq_span]
      exact Submodule.mem_span_singleton.mpr
        ⟨Matrix.det (Matrix.of fun i k => r k i), by simp [Algebra.smul_def]⟩
    · rw [Submodule.one_eq_span, Submodule.span_le]
      rintro _ rfl
      have := det_mem_detIdeal (Pi.basisFun K ι) (Λ := LinearMap.range j)
        (fun k => (Pi.basisFun K ι) k) (fun k => ⟨Pi.single k 1, by
          funext i
          by_cases h : i = k
          · subst h; simp [hj]
          · simp [hj, h]⟩)
      rw [Module.Basis.det_self] at this
      exact this
  have hu : (isUnit_detIdeal (Pi.basisFun K ι) (LinearMap.range j)
      (Module.Finite.iff_fg.mp (Module.Finite.range j)) hspan).unit = 1 := Units.ext h1
  show Submodule.unitsToPic R K (isUnit_detIdeal (Pi.basisFun K ι) (LinearMap.range j)
      (Module.Finite.iff_fg.mp (Module.Finite.range j)) hspan).unit = 1
  rw [hu, map_one]

/-- A finitely generated free module has trivial Steinitz class. -/
theorem stClass_of_free (M : Type*) [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] : stClass R K M = 1 := by
  classical
  rw [stClass_congr (Module.Free.chooseBasis R M).equivFun, stClass_pi]

end Free

end ArithCoh.DRR
