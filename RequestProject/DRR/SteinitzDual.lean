module

public import RequestProject.DRR.Duality

/-!
# Duality of the Steinitz class through actual lattice charts

The finite dual-basis family exists for every finite projective module, including nonfree ones.
Only the fraction-field vector space receives a basis. The determinant-ideal identity from
`Duality` supplies the class identity; no classification of projective modules is used.
-/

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

/-- The canonical fraction-field chart of a finite projective module is injective.
The proof uses a finite dual-basis family, without choosing a basis of the module. -/
theorem canChart_injective [Module.Finite R A] [Module.Projective R A] :
    Function.Injective (TensorProduct.mk R K A 1) := by
  obtain ⟨m, x, f, h⟩ := exists_dual_family (R := R) A
  let j := TensorProduct.mk R K A 1
  have hV : IsBaseChange K j := TensorProduct.isBaseChange R A K
  intro a b hab
  have hf : ∀ k, f k a = f k b := by
    intro k
    apply IsFractionRing.injective R K
    calc
      algebraMap R K (f k a) = dualChart j hV (f k) (j a) :=
        (dualChart_apply j hV (f k) a).symm
      _ = dualChart j hV (f k) (j b) := congrArg (dualChart j hV (f k)) hab
      _ = algebraMap R K (f k b) := dualChart_apply j hV (f k) b
  rw [← h a, ← h b]
  exact Finset.sum_congr rfl fun k _ => congrArg (fun c : R => c • x k) (hf k)

/-- **D1.** The Steinitz classes of a finite projective module and its ordinary dual are inverse.
The proof pairs the actual canonical lattice with its dual chart, applies the determinant-ideal
duality theorem, and then passes to `Pic R`. -/
theorem stClass_dual_mul (A : Type*) [AddCommGroup A] [Module R A]
    [Module.Finite R A] [Module.Projective R A] :
    stClass R K (Module.Dual R A) * stClass R K A = 1 := by
  classical
  let V := K ⊗[R] A
  let j : A →ₗ[R] V := TensorProduct.mk R K A 1
  have hV : IsBaseChange K j := TensorProduct.isBaseChange R A K
  let J := dualChart j hV
  let b := canBasis R K A
  have hspan := canLattice_span_eq_top R K A
  have hdspan := dualChart_span_eq_top j hV
  have hi := canChart_injective (R := R) (K := K) (A := A)
  have hdi := dualChart_injective j hV
  obtain ⟨m, x, f, h⟩ := exists_dual_family (R := R) A
  have hpair : ∀ φ ∈ LinearMap.range J, ∀ v ∈ LinearMap.range j,
      ∃ r : R, algebraMap R K r = φ v := by
    rintro _ ⟨φ, rfl⟩ _ ⟨a, rfl⟩
    exact ⟨φ a, (dualChart_apply j hV φ a).symm⟩
  have hdet := detIdeal_dual_mul b (LinearMap.range j) (LinearMap.range J) hpair
    (fun k => j (x k)) (fun k => J (f k))
    (fun k => LinearMap.mem_range_self j (x k))
    (fun k => LinearMap.mem_range_self J (f k))
    (dualChart_reconstruction j hV x f h)
  rw [stClass_eq_detClass_of_chart b.dualBasis J hdi hdspan,
    stClass_eq_detClass_of_chart b j hi hspan]
  unfold detClass
  rw [← map_mul]
  have hu :
      (isUnit_detIdeal b.dualBasis (LinearMap.range J)
        (Module.Finite.iff_fg.mp (Module.Finite.range J)) hdspan).unit *
      (isUnit_detIdeal b (LinearMap.range j)
        (Module.Finite.iff_fg.mp (Module.Finite.range j)) hspan).unit = 1 := by
    apply Units.ext
    simpa using hdet
  rw [hu, map_one]

/-- **D1**, inverse formulation for every finite projective module. -/
theorem stClass_dual (A : Type*) [AddCommGroup A] [Module R A]
    [Module.Finite R A] [Module.Projective R A] :
    stClass R K (Module.Dual R A) = (stClass R K A)⁻¹ :=
  eq_inv_of_mul_eq_one_left (stClass_dual_mul (R := R) (K := K) A)

end ArithCoh.DRR
