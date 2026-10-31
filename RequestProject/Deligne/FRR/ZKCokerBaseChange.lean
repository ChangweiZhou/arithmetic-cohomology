import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Tower
import RequestProject.Deligne.TwoChart

/-! # Row Z15 `hdual` (R3), step 6: `ℂ ⊗_K −` preserves cokernels and dimension (worker wF1)

Pure algebra. `K → L` a field extension (FRR: `σ : K → ℂ`), `f : M → N` a `K`-linear map.
* **`zd_finrank_coker_baseChange`**: `dim_L ((L ⊗ N) / im(L ⊗ f)) = dim_K (N / im f)` (right exactness of `L ⊗_K −`,
  `Module.finrank_baseChange`);
* `zdCokerBaseChangeEquiv`: the `L`-linear equivalence `(L ⊗ N) / im(L ⊗ f) ≃ L ⊗ (N / im f)`;
* **`zd_finrank_coker_congr`**: if a two-term complex `g : P → Q` over `L` is identified (`L`-linearly, compatibly)
  with `L ⊗ f`, then `dim_L coker g = dim_K coker f`;
* **`zd_finrank_coker_cech2`**: `dim_L coker(cech2 (L ⊗ r₀) (L ⊗ r₁)) = dim_K coker(cech2 r₀ r₁)` (the form of
  `TwoChartHR.hr1Equiv` with chart sections `L ⊗ Iᵢ`); **`zd_range_cech2_incl`**: for subspaces `I₀, I₁ ≤ I₀₁`,
  `im(cech2 incl incl) = (I₀ ⊔ I₁) ∩ I₀₁`, so the cokernel is FRR's `I₀₁ ⧸ (I₀ ⊔ I₁).comap I₀₁.subtype`.
-/

noncomputable section
set_option autoImplicit false
open TensorProduct LinearMap Module

namespace ArithCoh.Deligne.FRR

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (f : M →ₗ[K] N)

theorem zd_exact_baseChange_mkQ :
    Function.Exact (f.baseChange L) ((LinearMap.range f).mkQ.baseChange L) := by
  rw [baseChange_eq_ltensor, baseChange_eq_ltensor]
  exact lTensor_exact L (exact_map_mkQ_range f) (Submodule.mkQ_surjective _)

theorem zd_surjective_baseChange_mkQ :
    Function.Surjective ((LinearMap.range f).mkQ.baseChange L) := by
  rw [baseChange_eq_ltensor]
  exact lTensor_surjective L (Submodule.mkQ_surjective _)

/-- `(L ⊗ N) / im(L ⊗ f) ≃ₗ[L] L ⊗ (N / im f)`. -/
def zdCokerBaseChangeEquiv :
    ((L ⊗[K] N) ⧸ LinearMap.range (f.baseChange L)) ≃ₗ[L] L ⊗[K] (N ⧸ LinearMap.range f) :=
  (zd_exact_baseChange_mkQ f).linearEquivOfSurjective (zd_surjective_baseChange_mkQ f)

/-- **Base change preserves the dimension of a cokernel.** -/
theorem zd_finrank_coker_baseChange :
    finrank L ((L ⊗[K] N) ⧸ LinearMap.range (f.baseChange L)) = finrank K (N ⧸ LinearMap.range f) := by
  rw [(zdCokerBaseChangeEquiv f).finrank_eq, Module.finrank_baseChange]

/-- **A two-term complex over `L` identified with `L ⊗ f` has the cokernel dimension of `f`.** -/
theorem zd_finrank_coker_congr {P Q : Type*} [AddCommGroup P] [Module L P] [AddCommGroup Q] [Module L Q]
    (g : P →ₗ[L] Q) (eP : P ≃ₗ[L] L ⊗[K] M) (eQ : Q ≃ₗ[L] L ⊗[K] N)
    (hc : ∀ p, eQ (g p) = f.baseChange L (eP p)) :
    finrank L (Q ⧸ LinearMap.range g) = finrank K (N ⧸ LinearMap.range f) := by
  have hr : (LinearMap.range g).map eQ.toLinearMap = LinearMap.range (f.baseChange L) := by
    ext q
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨eP p, (hc p).symm⟩
    · rintro ⟨m, rfl⟩; exact ⟨g (eP.symm m), ⟨_, rfl⟩, by rw [hc, LinearEquiv.apply_symm_apply]⟩
  rw [← zd_finrank_coker_baseChange (L := L) f, ← hr]
  exact (Submodule.Quotient.equiv _ _ eQ rfl).finrank_eq

section Cech
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {M0 M1 M01 : Type u} [AddCommGroup M0] [Module K M0] [AddCommGroup M1] [Module K M1]
  [AddCommGroup M01] [Module K M01]

/-- **The two-chart cokernel after base change.** -/
theorem zd_finrank_coker_cech2 (r0 : M0 →ₗ[K] M01) (r1 : M1 →ₗ[K] M01) :
    finrank L ((L ⊗[K] M01) ⧸ LinearMap.range (cech2 (r0.baseChange L) (r1.baseChange L))) =
      finrank K (M01 ⧸ LinearMap.range (cech2 r0 r1)) :=
  zd_finrank_coker_congr (cech2 r0 r1) (cech2 (r0.baseChange L) (r1.baseChange L))
    (TensorProduct.prodRight K L L M0 M1).symm (LinearEquiv.refl L _) fun p => by
      rw [LinearEquiv.refl_apply, cech2_baseChange]
      simp

/-- **The image of the inclusion Čech map** is `(I₀ ⊔ I₁) ∩ I₀₁`. -/
theorem zd_range_cech2_incl {V : Type u} [AddCommGroup V] [Module K V] {I0 I1 I01 : Submodule K V}
    (h0 : I0 ≤ I01) (h1 : I1 ≤ I01) :
    LinearMap.range (cech2 (Submodule.inclusion h0) (Submodule.inclusion h1)) = (I0 ⊔ I1).comap I01.subtype := by
  ext m
  simp only [LinearMap.mem_range, cech2_apply, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    simp only [Submodule.coe_sub, Submodule.coe_inclusion]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right b.2) (Submodule.mem_sup_left a.2)
  · intro hm
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
    exact ⟨(⟨-a, neg_mem ha⟩, ⟨b, hb⟩), Subtype.ext (by simp [← hab, add_comm])⟩

end Cech

end ArithCoh.Deligne.FRR
