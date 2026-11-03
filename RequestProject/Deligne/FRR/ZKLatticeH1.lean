import RequestProject.Deligne.FRR.ZKLatticeGlue
import RequestProject.Deligne.FRR.ZDualLatticeModel

/-! # Row Z15 `hdual` (R3), step (a): the lattice `H¹` as `K·Γ(V₀ ⊓ V₁, O(D)) / (I₀ + I₁)` (worker wF1)

* `zd_range_cech_map`: inside `F`, the image of the lattice Čech differential is `zdLat b₀ ⊔ zdLat b₁`;
* `zd_cech_quot_equiv`: `Σ k[x^±]b₀ ⧸ range(zdLatCech) ≃ₗ M₀₁ ⧸ (M₀ ⊔ M₁)` for `Σ k[x^±]b₀ = M₀₁`,
  `Σ k[x]b₀ = M₀`, `Σ k[y]b₁ = M₁` (all inside `F`);
* **`frrZK_lat01_eq`**: for a lattice model of `I₀`, `I₁` (`zdLat b₀ = I₀`, `zdLat b₁ = I₁`), `Σ K[x^±]b₀ = I₀₁ = K·L_{V₀⊓V₁}(φ)`
  (`zd_mem_lat01_iff`, `frrZK_glue_side`);
* **`frrZK_h1_finrank_eq`**: `finrank_K (Σ K[x^±]b₀ ⧸ range zdLatCech) = finrank_K (I₀₁ ⧸ (I₀ ⊔ I₁))`, so `hD1` of
  `frrZ_hdual_of_comparisons` is `faltingsZetaH1 d = finrank_K (K·Γ(V₀ ⊓ V₁, O(D)) / (K·Γ(V₀, O(D)) + K·Γ(V₁, O(D))))`.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial NumberField IntermediateField Module
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open ArithCoh.Deligne.A06

namespace ArithCoh.Deligne.FRR
universe u

section Alg
variable {k E F : Type u} [Field k] [Field E] [Algebra k E] [Field F] [Algebra E F] [Algebra k F]
  [IsScalarTower k E F] {r : ℕ} (x : Eˣ) {g : Matrix (Fin r) (Fin r) (LaurentPolynomial k)} {a a' : Fin r → F}
  (hg : ∀ j, a' j = ∑ i, zdφ01 k x (g i j) • a i)

theorem zd_range_cech_map :
    (LinearMap.range (zdLatCech x hg)).map (zdLat (zdφ01 k x) a).subtype =
      zdLat (zdφ0 k x) a ⊔ zdLat (zdφ1 k x) a' := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨⟨m0, m1⟩, rfl⟩, rfl⟩
    simp only [Submodule.coe_subtype, cech2_apply, Submodule.coe_sub, Submodule.coe_inclusion]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right m1.2) (Submodule.mem_sup_left m0.2)
  · rw [sup_le_iff]
    constructor
    · intro m hm
      refine ⟨zdLatCech x hg (-⟨m, hm⟩, 0), ⟨_, rfl⟩, ?_⟩
      simp
    · intro m hm
      refine ⟨zdLatCech x hg (0, ⟨m, hm⟩), ⟨_, rfl⟩, ?_⟩
      simp

/-- `Σ k[x^±]b₀ ⧸ range(zdLatCech) ≃ₗ M₀₁ ⧸ (M₀ ⊔ M₁)`. -/
def zd_cech_quot_equiv (M01 : Submodule k F) (h01 : zdLat (zdφ01 k x) a = M01) :
    (zdLat (zdφ01 k x) a ⧸ LinearMap.range (zdLatCech x hg)) ≃ₗ[k]
      (M01 ⧸ (zdLat (zdφ0 k x) a ⊔ zdLat (zdφ1 k x) a').comap M01.subtype) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ h01) (by
    ext m
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    rw [← zd_range_cech_map x hg]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, hnm⟩
      exact ⟨n, hn, Subtype.ext hnm⟩)

end Alg

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  [Algebra K C.X.functionField]
  (hK : ∀ r : 𝓞 K, algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) = frrZGerm ⊤ trivial (baseHom C.f r))
  {ι : Type} (V : ι → C.X.Opens) (hV : ∀ i, genericPoint C.X ∈ V i) {φ : ι → C.X.functionFieldˣ}
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (hη0 : genericPoint C.X ∈ frrZKChartV0 C σ hSmooth) (hη1 : genericPoint C.X ∈ frrZKChartV1 C σ hSmooth)
  (hcov : ∀ x : C.X, ∃ i, x ∈ V i)
  (hgt : ∀ i j, ∃ t : Γ(C.X, V i ⊓ V j), frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ t * (φ j : C.X.functionField) = φ i)
  (hx : Transcendental K (frrZKx C σ hSmooth hη0))

include hK hcov hgt in
/-- **`Σ K[x^±]b₀ = K·Γ(V₀ ⊓ V₁, O(D))`** for a lattice model of `I₀`. -/
theorem frrZK_lat01_eq {r : ℕ} (b0 : Fin r → C.X.functionField)
    (hb0 : zdLat (zdφ0 K (frrZKUnit _ hx)) b0 =
      Submodule.span K (frrZRatOn V hV (frrZKChartV0 C σ hSmooth) hη0 φ : Set C.X.functionField)) :
    zdLat (zdφ01 K (frrZKUnit _ hx)) b0 = Submodule.span K
      (frrZRatOn V hV (frrZKChartV0 C σ hSmooth ⊓ frrZKChartV1 C σ hSmooth) ⟨hη0, hη1⟩ φ : Set C.X.functionField) := by
  ext m
  rw [zd_mem_lat01_iff]
  simp only [frrZK_unit_zpow_smul, hb0]
  exact frrZK_glue_side C hK V hV hcov hgt (frrZKChartV0_affine C σ hSmooth) (frrZKRatio0 C σ hSmooth)
    (frrZKChartV_inf_eq0 C σ hSmooth).symm ⟨hη0, hη1⟩ m

include hK hcov hgt in
/-- **(R3)(a)**: the lattice `H¹` is `dim_K I₀₁ / (I₀ + I₁)`. -/
theorem frrZK_h1_finrank_eq {r : ℕ} {b0 b1 : Fin r → C.X.functionField}
    {g : Matrix (Fin r) (Fin r) (LaurentPolynomial K)}
    (hg : ∀ j, b1 j = ∑ i, zdφ01 K (frrZKUnit _ hx) (g i j) • b0 i)
    (hb0 : zdLat (zdφ0 K (frrZKUnit _ hx)) b0 =
      Submodule.span K (frrZRatOn V hV (frrZKChartV0 C σ hSmooth) hη0 φ : Set C.X.functionField))
    (hb1 : zdLat (zdφ1 K (frrZKUnit _ hx)) b1 =
      Submodule.span K (frrZRatOn V hV (frrZKChartV1 C σ hSmooth) hη1 φ : Set C.X.functionField)) :
    finrank K (zdLat (zdφ01 K (frrZKUnit _ hx)) b0 ⧸ LinearMap.range (zdLatCech _ hg)) =
      finrank K (Submodule.span K (frrZRatOn V hV (frrZKChartV0 C σ hSmooth ⊓ frrZKChartV1 C σ hSmooth)
          ⟨hη0, hη1⟩ φ : Set C.X.functionField) ⧸
        (Submodule.span K (frrZRatOn V hV (frrZKChartV0 C σ hSmooth) hη0 φ : Set C.X.functionField) ⊔
          Submodule.span K (frrZRatOn V hV (frrZKChartV1 C σ hSmooth) hη1 φ : Set C.X.functionField)).comap
          (Submodule.span K (frrZRatOn V hV (frrZKChartV0 C σ hSmooth ⊓ frrZKChartV1 C σ hSmooth)
            ⟨hη0, hη1⟩ φ : Set C.X.functionField)).subtype) := by
  rw [← hb0, ← hb1]
  exact (zd_cech_quot_equiv _ hg _ (frrZK_lat01_eq C hK V hV σ hSmooth hη0 hη1 hcov hgt hx b0 hb0)).finrank_eq

end ArithCoh.Deligne.FRR
