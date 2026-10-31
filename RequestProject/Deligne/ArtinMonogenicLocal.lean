import RequestProject.Deligne.LocCycKaehler
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# A06 M9: a local artinian `k`-algebra with residue field `k` and cyclic `Ω` is `k[π]`

* `resConst`, `subRes`, `cotDer`: the derivation `r ↦ [r − c(r)] ∈ Q/Q²` (`c` the residue constant);
* `exists_adjoin_eq_top_local`: `Ω_{R/k} = R ω₀` gives `Q/Q²` cyclic, so `Q = (π)` (Nakayama),
  and `R = k[π]` since `π` is nilpotent.
**General**: any field `k`.
-/

noncomputable section
universe u
namespace ArithCoh.Deligne.A06.LC

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] (Q : Ideal R)
  (hres : Function.Surjective (algebraMap k (R ⧸ Q)))

/-- The residue map `R → k` composed with `k → R` (a `k`-algebra retraction onto constants). -/
def resConst [Q.IsMaximal] : R →ₐ[k] R :=
  (Algebra.ofId k R).comp (((AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ Q))
    ⟨(algebraMap k (R ⧸ Q)).injective, hres⟩).symm.toAlgHom).comp (Ideal.Quotient.mkₐ k Q))

lemma sub_resConst_mem [Q.IsMaximal] (r : R) : r - resConst Q hres r ∈ Q := by
  rw [← Ideal.Quotient.eq]
  simp only [resConst, AlgHom.comp_apply, Algebra.ofId_apply]
  have := (AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ Q))
    ⟨(algebraMap k (R ⧸ Q)).injective, hres⟩).apply_symm_apply (Ideal.Quotient.mkₐ k Q r)
  rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  exact this.symm

lemma resConst_of_mem [Q.IsMaximal] {q : R} (hq : q ∈ Q) : resConst Q hres q = 0 := by
  simp [resConst, Ideal.Quotient.eq_zero_iff_mem.mpr hq]

/-- `r ↦ r − c(r) ∈ Q`. -/
def subRes [Q.IsMaximal] : R →ₗ[k] Q :=
  LinearMap.codRestrict (Q.restrictScalars k)
    (LinearMap.id - (resConst Q hres).toLinearMap) (sub_resConst_mem Q hres)

@[simp] lemma subRes_apply [Q.IsMaximal] (r : R) : (subRes Q hres r : R) = r - resConst Q hres r := rfl

lemma toCotangent_smul_mem [Q.IsMaximal] (r : R) (y : Q) :
    r • Q.toCotangent y = resConst Q hres r • Q.toCotangent y := by
  rw [← sub_eq_zero, ← sub_smul, ← map_smul, Ideal.toCotangent_eq_zero]
  rw [SetLike.val_smul, smul_eq_mul, pow_two]
  exact Ideal.mul_mem_mul (sub_resConst_mem Q hres r) y.2

/-- The derivation `r ↦ [r − c(r)] ∈ Q/Q²`. -/
def cotDer [Q.IsMaximal] : Derivation k R Q.Cotangent :=
  Derivation.mk' ((Q.toCotangent.restrictScalars k).comp (subRes Q hres)) fun r s => by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars]
    rw [toCotangent_smul_mem Q hres r, toCotangent_smul_mem Q hres s]
    have h : resConst Q hres r • Q.toCotangent (subRes Q hres s) +
        resConst Q hres s • Q.toCotangent (subRes Q hres r) =
        Q.toCotangent (resConst Q hres r • subRes Q hres s + resConst Q hres s • subRes Q hres r) := by
      rw [map_add, LinearMap.map_smul, LinearMap.map_smul]
    rw [h, Ideal.toCotangent_eq]
    have e : ((subRes Q hres (r * s) : R) - ((resConst Q hres r • subRes Q hres s +
        resConst Q hres s • subRes Q hres r : Q) : R)) = (subRes Q hres r : R) * subRes Q hres s := by
      simp only [subRes_apply, map_mul, Submodule.coe_add, SetLike.val_smul, smul_eq_mul]
      ring
    rw [e, pow_two]
    exact Ideal.mul_mem_mul (subRes Q hres r).2 (subRes Q hres s).2

/-- **A local artinian `k`-algebra with residue field `k` and cyclic `Ω` is `k[π]`.** -/
theorem exists_adjoin_eq_top_local [IsLocalRing R] [IsArtinianRing R]
    (hres : Function.Surjective (algebraMap k (R ⧸ IsLocalRing.maximalIdeal R)))
    (ω0 : Ω[R⁄k]) (hω0 : ∀ ω : Ω[R⁄k], ∃ b : R, ω = b • ω0) :
    ∃ π ∈ IsLocalRing.maximalIdeal R, Algebra.adjoin k {π} = ⊤ := by
  set Q := IsLocalRing.maximalIdeal R
  let D' := (cotDer Q hres).liftKaehlerDifferential
  obtain ⟨π, hπ⟩ := Q.toCotangent_surjective (D' ω0)
  have hQ : Q ≤ Submodule.span R {(π : R)} ⊔ Q • (⊤ : Submodule R R) • Q := by
    intro q hq
    obtain ⟨b, hb⟩ := hω0 (KaehlerDifferential.D k R q)
    have h1 : Q.toCotangent ⟨q, hq⟩ = Q.toCotangent (b • π) := by
      have : cotDer Q hres q = Q.toCotangent ⟨q, hq⟩ := by
        change Q.toCotangent (subRes Q hres q) = _
        congr 1; ext; simp [resConst_of_mem Q hres hq]
      rw [← this, ← (cotDer Q hres).liftKaehlerDifferential_comp_D, LinearMap.map_smul, hπ]
      change D' (KaehlerDifferential.D k R q) = _
      rw [hb, LinearMap.map_smul]
    rw [Ideal.toCotangent_eq, pow_two] at h1
    have : q = b * π + (q - b * π) := by ring
    rw [this]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) ?_
    rw [Submodule.top_smul]
    exact h1
  have hJ : Q ≤ Ideal.jacobson ⊥ := (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  have hQπ : Q ≤ Submodule.span R {(π : R)} := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian Q) hJ ?_
    rw [Submodule.top_smul] at hQ; exact hQ
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  have hπN : (π : R) ^ N = 0 := by
    have := Ideal.pow_mem_pow (hJ π.2) N
    rwa [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  have step : ∀ m : ℕ, ∀ r : R, ∃ s ∈ Algebra.adjoin k {(π : R)}, ∃ t : R, r - s = (π : R) ^ m * t := by
    intro m
    induction m with
    | zero => exact fun r => ⟨0, Subalgebra.zero_mem _, r, by simp⟩
    | succ m ih =>
      intro r
      obtain ⟨s, hs, t, ht⟩ := ih r
      obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (hQπ (sub_resConst_mem Q hres t))
      refine ⟨s + resConst Q hres t * (π : R) ^ m, ?_, u, ?_⟩
      · refine Subalgebra.add_mem _ hs (Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _
          (Algebra.subset_adjoin (Set.mem_singleton _)) m))
        simp only [resConst, AlgHom.comp_apply, Algebra.ofId_apply]
        exact Subalgebra.algebraMap_mem _ _
      · rw [smul_eq_mul] at hu
        linear_combination ht - (π : R) ^ m * hu
  refine ⟨π, π.2, eq_top_iff.mpr fun r _ => ?_⟩
  obtain ⟨s, hs, t, ht⟩ := step N r
  rw [hπN, zero_mul, sub_eq_zero] at ht
  exact ht ▸ hs

end ArithCoh.Deligne.A06.LC
