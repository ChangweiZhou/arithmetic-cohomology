import RequestProject.Deligne.FRR.ZCliffordProduct
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
/-! # The product inequality after a finite base change (worker wF1, row Z15 (iv)/(v) ⇒ `hmul`)

`F = K(X_K)`, `K'/K` an extension, `F'` a field over `F` and `K'` (FRR: `F' = K'(X_{K'})`) with
`K' ⊗_K F ↪ F'` (`hdisj`; geometric integrality of `X_K`). For a `K`-subspace `V ⊆ F`, `frrZBC V = K'·V ⊆ F'`.
* `frrZBC_finrank`: `dim_{K'} K'·V = dim_K V` (`K'` flat over `K`, then `hdisj`);
* `frrZBC_mul`: `K'·(V W) = (K'·V)(K'·W)`;
* **`frrZ_finrank_add_le_mul_of_baseChange`**: a valuation of `F'` trivial on `K'` with residue field `K'`
  (a `K'`-rational point, `hK`, `hres`) gives `dim V + dim W ≤ dim (V W) + 1` over `K`, by the compiled
  `frrVal_finrank_add_le_mul` over `K'`.
-/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace ArithCoh.Deligne.FRR
variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F'] [Algebra K K'] [Algebra K F]
  [Algebra K F'] [Algebra K' F'] [Algebra F F'] [IsScalarTower K K' F'] [IsScalarTower K F F']

variable (K' F') in
/-- The `K'`-span in `F'` of a `K`-subspace `V ⊆ F` (`V ⊗_K K'` when `K'` and `F` are disjoint). -/
def frrZBC (V : Submodule K F) : Submodule K' F' :=
  Submodule.span K' ((V.map (IsScalarTower.toAlgHom K F F').toLinearMap : Submodule K F') : Set F')

theorem frrZBC_eq_range (V : Submodule K F) :
    frrZBC K' F' V = LinearMap.range
      (((IsScalarTower.toAlgHom K F F').toLinearMap ∘ₗ V.subtype).liftBaseChange K') := by
  rw [LinearMap.range_liftBaseChange, LinearMap.range_comp, Submodule.range_subtype]
  rfl

/-- **Dimension is preserved** when `K' ⊗_K F → F'` is injective. -/
theorem frrZBC_finrank
    (hdisj : Function.Injective ((IsScalarTower.toAlgHom K F F').toLinearMap.liftBaseChange K'))
    (V : Submodule K F) : Module.finrank K' (frrZBC K' F' V) = Module.finrank K V := by
  have hcomp : ((IsScalarTower.toAlgHom K F F').toLinearMap ∘ₗ V.subtype).liftBaseChange K' =
      ((IsScalarTower.toAlgHom K F F').toLinearMap.liftBaseChange K') ∘ₗ (V.subtype.baseChange K') := by
    ext; simp
  have hinj : Function.Injective
      (((IsScalarTower.toAlgHom K F F').toLinearMap ∘ₗ V.subtype).liftBaseChange K') := by
    rw [hcomp, LinearMap.coe_comp]
    refine hdisj.comp ?_
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ V.injective_subtype
  rw [frrZBC_eq_range, LinearMap.finrank_range_of_inj hinj, Module.finrank_baseChange]

/-- **Products commute with `K'`-spans**: `K'·(V W) = (K'·V)(K'·W)`. -/
theorem frrZBC_mul (V W : Submodule K F) :
    frrZBC K' F' (V * W) = frrZBC K' F' V * frrZBC K' F' W := by
  unfold frrZBC
  rw [Submodule.span_mul_span, Submodule.map_mul, Submodule.mul_eq_span_mul_set,
    Submodule.span_span_of_tower]

theorem frrZBC_fg {V : Submodule K F} (hV : V.FG) : (frrZBC K' F' V).FG := by
  obtain ⟨s, hs⟩ := hV.map (IsScalarTower.toAlgHom K F F').toLinearMap
  refine ⟨s, ?_⟩
  unfold frrZBC
  rw [← hs, Submodule.span_span_of_tower]

omit [Algebra K K'] [IsScalarTower K K' F'] in
theorem frrZBC_ne_bot {V : Submodule K F} (hV : V ≠ ⊥) : frrZBC K' F' V ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  rw [Submodule.ne_bot_iff]
  refine ⟨algebraMap F F' x, Submodule.subset_span ⟨x, hx, rfl⟩, ?_⟩
  exact (map_ne_zero _).mpr hx0

/-- **The product inequality over `K` from a `K'`-rational place of `F'`** (`K' ⊗_K F ↪ F'`). -/
theorem frrZ_finrank_add_le_mul_of_baseChange
    (hdisj : Function.Injective ((IsScalarTower.toAlgHom K F F').toLinearMap.liftBaseChange K'))
    (v : AddValuation F' (WithTop ℤ)) (hK : ∀ c : K', c ≠ 0 → v (algebraMap K' F' c) = 0)
    (hres : ∀ f g : F', f ≠ 0 → g ≠ 0 → v f = v g → ∃ c : K', v f < v (f - c • g))
    (V W : Submodule K F) (hVf : V.FG) (hWf : W.FG) (hV : V ≠ ⊥) (hW : W ≠ ⊥) :
    Module.finrank K V + Module.finrank K W ≤ Module.finrank K (V * W : Submodule K F) + 1 := by
  have h := frrVal_finrank_add_le_mul hK hres (frrZBC K' F' V) (frrZBC K' F' W) (frrZBC_fg hVf)
    (frrZBC_fg hWf) (frrZBC_ne_bot hV) (frrZBC_ne_bot hW)
  rwa [← frrZBC_mul, frrZBC_finrank hdisj, frrZBC_finrank hdisj, frrZBC_finrank hdisj] at h
end ArithCoh.Deligne.FRR
